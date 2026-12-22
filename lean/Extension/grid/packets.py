"""Generate ordinary Lean proof data for the octahedral covering lemma.

This is a search program. All choices it makes are checked by GridEngine.
The proof of soundness of that engine does not assume properties of this
program or of the implementation of the independent search.
"""
from pathlib import Path as P
import collections, itertools as it, time, sys, subprocess, functools
import json, gc, hashlib, zlib, os, tempfile

sys.dont_write_bytecode = True
ROOT = P(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'computations/independent'))
import independent as ip

catalog = []
byf = collections.defaultdict(list)
mask5 = {}
def five_mask(j,v,q,u,d,ma):
 x=0
 for E,X,S in it.product(range(5),range(5),[1,2]):
  W=S*pow(v,-1,5)%5
  t=((-24*v*E+j*(1+6*X*X)-2*u*q-6*X*j*j*W+(2*j*j*j-4*d*q*q*q)*W*W)*pow(12*q,-1,5))%5
  x|=((ma>>t)&1)<<((E*5+X)*2+S-1)
 return x

def load_tables(directory):
 assert __debug__
 if catalog:return
 data=json.loads((directory/'substitutions.json').read_bytes())
 for fi,(f,rs) in enumerate(data):
  for h,g,_,_ in rs:
   two,three,five=(sum(x<<j for j,x in enumerate(t)) for t in ip.criterion((h,tuple(g))))
   U=sum(f);D=sum(x**3 for x in f)
   code=f[0]+(f[2]<<8)+(U<<16)+(D<<26)+(two<<52)+(three<<563)+((five//2)<<927)
   byf[fi].append(len(catalog))
   catalog.append((fi,tuple(f),U,D,two,three,five//2,code))
 assert len(catalog)==1493
 for j,v,q,u,d,ma in it.product(range(5),range(1,5),range(1,5),range(5),range(5),[12,18,19,30,31]):
  mask5[j,v,q,u,d,ma]=five_mask(j,v,q,u,d,ma)
def val3(alpha,b,d,n,k,r,Y,P):
 fi,f,U,D,two,three,five,code=catalog[alpha]
 q=3**b;v=1<<d;M=3**(k-b);g=3*M
 assert (n-v*r)%q==0
 z=(n-v*r)//q%g;s=q*pow(v,-1,g)%g
 h=(z-2*U)*P+6*z*Y*Y-6*s*z*z*Y+2*s*s*(z*z*z-2*D)
 assert h%3==0,(alpha,b,d,n,k,r,Y,P)
 return h//3*pow(4,-1,M)%M
@functools.lru_cache(65536)
def mbit(alpha,b,d,n,A,pr):
 fi,f,U,D,two,three,five,code=catalog[alpha]
 q=3**b
 assert (n*A-2*U*q)%4==0
 return ((n*A-2*U*q)//4*pow(3*q,-1,1<<pr))%(1<<pr)
def accepted(fi,d,b,n,Ai,bits,k,r,Y,P):
 mu=k-b;pow3=3**mu
 for alpha in byf[fi]:
  _,f,U,D,two,three,five,code=catalog[alpha]
  mp=val3(alpha,b,d,n,k,r,Y,P)
  if not three>>((pow3-1)//2+mp)&1:continue
  lam=min(bits,1+d,27-d)
  if not two>>((1<<lam)-1+mbit(alpha,b,d,n,Ai,lam))&1:continue
  for h in range(lam+1):
   if two>>((1<<h)-1+mbit(alpha,b,d,n,Ai,h))&1:break
  p=max(0,h+2-((n&-n).bit_length()-1))
  yield alpha,p,Ai%(1<<p),h
def parse(raw):
 lines=iter(raw.splitlines())
 for l in lines:
  if not l:continue
  assert l.startswith(b'J'),l
  need=set();arms=collections.defaultdict(set);keys=collections.defaultdict(set)
  y,z,lvl,Ai,bits,fr,ns,mask=map(int,l.split()[1:]);w=33554432>>lvl
  job=(y,y+w,z,z+w,Ai,bits,mask)
  for _ in range(fr):
   f=int(next(lines));f,c=divmod(f,244);f,b=divmod(f,244);k,a=divmod(f,244)
   need.add((k,a,b,c))
  seen=set()
  for _ in range(ns):
   fi,d,b,n,cap,k,r,Y,P=map(int,next(lines).split())
   token=fi,d,b,n,cap,k,r,Y,P
   if token in seen:continue
   seen.add(token)
   acc=list(accepted(fi,d,b,n,Ai,bits,k,r,Y,P))
   assert acc,(fi,d,b,n,Ai,bits,k,r,Y,P)
   for alpha,p,a,h in acc:
    key=alpha,d,b,n
    keys[key].add((p,a,h))
    arms[cap,k,r,Y,P].add(key)
  yield job,need,arms,keys
def pack(l,w):
 n=0
 for x in reversed(l):
  assert 0<=x<1<<w
  n=n<<w|x
 return n
def numeral(n,w=16384):
 if n.bit_length()<=w:return hex(n)
 s=(n.bit_length()//2+w-1)//w*w
 return 'Nat.lor ('+numeral(n%(1<<s),w)+') (Nat.shiftLeft ('+numeral(n>>s,w)+') '+str(s)+')'

def minimize(c):
 jobs,need,arms,keys=c
 All=pack([row[-1]for row in jobs],50)
 geom={}

 for key,klist in keys.items():
  alpha,d,b,n=key; v=1<<d;q=3**b;W=1<<(25-d);w=W*q;J=W*n
  fi,f,U,D,two,three,ma,cd=catalog[alpha]
  L=2*D*w**3+536870912;B=(2*D+6*f[0]**3)*w**3
  m=mask5[n%5,v%5,q%5,U%5,D%5,ma]
  z=0
  for i,(y0,y1,z0,z1,Ai,bits,_h) in enumerate(jobs):
   if z1<=J<=y0+z0 and (y0+z1-J)**3+L<=y0**3 and y1**3<=(y1+z0-J)**3+B:
    if any(p<=bits+1 and Ai%(1<<p)==a for p,a,h in klist):z|=m<<(i*50)
  geom[key]=z
  assert z
 nodes=set()
 for cap,k,r,Y,P in arms:
  for j in range(cap,k+1):nodes.add((cap,j,r%(3**(j+1)),Y,P))
 from functools import lru_cache
 @lru_cache(None)
 def sub(cap,k,r,Y,P):
  return tuple((cap,k+1,r+3**(k+1)*i,Y,P)for i in range(3))
 @lru_cache(None)
 def result(key):
  if key not in nodes:return 0
  m=All
  for child in sub(*key):
   m&=result(child)
   if not m:break
  for x in arms.get(key,()):m|=geom[x]
  return m
 def cfg(k,a,b,c):
  m=3**k;M=3*m;H=(a+b+c)//3
  P=2*(a*b+a*c+b*c-3*H*H)%M
  for x in range(3):
   us=[(k+1,k+1,r+M*i,(H+x*m-r)%M,P)for r in [a,b,c]for i in range(3)]
   for i in range(3):
    for j in range(3):
     z=(x-i-j)%3
     yield us[i],us[3+j],us[6+z],(k+1,a+M*i,b+M*j,c+M*z)
 @lru_cache(None)
 def passes(f):
  if f not in need:return 0
  v=All
  for a,b,c,t in cfg(*f):
   r=result(a)|result(b)|result(c)
   if r&v!=v:r|=passes(t)
   v &= r
   if not v:break
  return v
 needU=collections.defaultdict(int)
 out=collections.defaultdict(set);kept=set()
 def choose(frame,miss):
  if not miss:return
  kept.add(frame)
  for a,b,c,t in cfg(*frame):
   residual=miss
   lst=[a,b,c]
   while residual and lst:
    h=max(lst,key=lambda q:((result(q)&residual).bit_count()*(2 if needU[q] else 1)))
    z=result(h)&residual
    if not z:break
    needU[h]|=z;residual^=z;lst.remove(h)
   if residual:
    assert t in need
    choose(t,residual)
 missing=All
 for x in range(3):
  k=(0,0,x,0,0)
  needU[k]|=result(k)&missing;missing&=~result(k)
 assert not missing or missing&passes((0,0,1,2))==missing
 if missing:choose((0,0,1,2),missing)
 refs=collections.defaultdict(int)
 def spread(key,miss):
  if not miss:return
  pool=list(arms.get(key,()))
  while pool:
   def score(x):return (geom[x]&miss).bit_count()*(3 if refs[x] else 2),geom[x].bit_count(),x
   x=max(pool,key=score);pool.remove(x)
   if not geom[x]&miss:break
   if x not in out[key]:out[key].add(x);refs[x]+=1
   miss&=~geom[x]
   if not miss:break
  if miss:
   for c in sub(*key):
    assert miss&result(c)==miss
    spread(c,miss)
 for key,miss in sorted(needU.items(),key=lambda q:-q[1].bit_count()):spread(key,miss)
 for f in [sub,passes,result]:f.cache_clear()
 return jobs,kept,out,{key:keys[key]for key in refs}

def encode(c):
 jobs,need,arms,keys=c
 # Positions are local to a single packet. Each chosen binary prefix is checked anew.
 atoms=[];indices={}
 for key in sorted(keys):
  indices[key]=[]
  alpha,d,b,n=key
  for p,a,h in sorted(keys[key]):
   m=mbit(alpha,b,d,n,a,h)
   assert p<=9 and n<1<<29
   code=alpha+(d<<11)+(b<<16)+(n<<20)+(p<<49)+(a<<53)+(h<<62)+(m<<66)
   atoms.append(code);indices[key].append(len(atoms))
 assert len(atoms)<65536
 # Compressed arithmetic subtrees. One word if a leaf has one certificate.
 nodes=set()
 for cap,k,r,Y,P in arms:
  for j in range(cap,k+1):nodes.add((cap,j,r%(3**(j+1)),Y,P))
 chunks={}
 def join(x,a,b,c):
  w=x+(a<<25)+(b<<50)+(c<<75)
  return chunks.setdefault(w,(1<<24)+len(chunks))
 def anyOf(codes):
  if len(codes)<=1:return codes[0] if codes else 0
  return join(codes[0],0,codes[1],anyOf(codes[2:]))
 @functools.lru_cache(None)
 def put(cap,k,r,Y,P):
  key=cap,k,r,Y,P
  if key not in nodes:return 0
  a=[]
  for atom in sorted(arms.get(key,())):
   alpha,d,b,n=atom
   m=val3(alpha,b,d,n,k,r,Y,P)
   a.extend(x+(m<<16)for x in indices[atom])
  h=anyOf(a)
  st=[put(cap,k+1,r+3**(k+1)*i,Y,P)for i in range(3)]
  if not any(st):return h
  assert all(st)
  return join(h,*st)
 root=pack([put(0,0,i,0,0) for i in range(3)],25)
 frames=[]
 index={key:i+1 for i,key in enumerate(sorted(need))}
 for k,a,b,c in sorted(need):
  m=3**k;M=3*m;H=(a+b+c)//3
  P=2*(a*b+a*c+b*c-3*H*H)%M
  record=[]
  for x in range(3):
   record.extend(put(k+1,k+1,r+M*i,(H+x*m-r)%M,P) for r in [a,b,c]for i in range(3))
   record.extend(index.get((k+1,a+M*i,b+M*j,c+M*((x-i-j)%3)),0)for i in range(3) for j in range(3))
  frames.append(pack(record,25))
 put.cache_clear()
 assert len(chunks)<1<<24 and len(frames)<65536
 tape=list(chunks)
 root+=index.get((0,0,1,2),0)<<75

 v=[len(jobs),pack([jobnum(t)for t in jobs],120),pack(atoms,74),pack(tape,100),pack(frames,1350),root]
 return v,[len(jobs),len(atoms),len(tape),len(frames),len(nodes)]

def jobnum(t):
 y0,y1,z0,z1,a,bits,*wm=t
 e=(y1-y0).bit_length()-1
 assert y1-y0==z1-z0==1<<e and 0<=e<=20
 assert y0<1<<27 and z0<1<<28 and bits in [6,8] and 0<=a<2<<(bits)
 mask=wm[0] if wm else (1<<50)-1
 return y0+(z0<<27)+(e<<55)+(a<<60)+(int(bits==8)<<69)+(mask<<70)
def emit(packets,tile,stem='part'):
 out=[];sl=[];proof=[]
 for i,(batch,_) in enumerate(packets):
  label=f'{stem}{tile}_{i}'
  n,js,atoms,tape,frames,root=batch
  out.append(f'private noncomputable def s{label} : Slice := ({n},\n  {numeral(js)})')
  out.append(f'private noncomputable def e{label} : Evidence := ⟨\n  '+',\n  '.join(numeral(x) for x in (atoms,tape,frames,root))+'⟩')
  out.append(f'private theorem ok{label} : Checked s{label} := ⟨e{label},by decide +kernel⟩')
  proof.append(f'ok{label}')
  sl.append(f's{label}')
 check='AllChecked.nil'
 for val in proof[::-1]:check=f'(AllChecked.cons {val} {check})'
 out.append(f'public theorem tile{tile} : Tile {tile} :=\n  ⟨['+', '.join(sl)+f'],{check},by decide +kernel⟩')
 return '\n\n'.join(out)+'\n'
prolog="""module
public import GridEngine
set_option maxHeartbeats 400000000
set_option maxRecDepth 65536
namespace Octahedral.Grid
"""
ending='\nend Octahedral.Grid\n'

def combine(rows):
 jobs=[]; need=set(); arms=collections.defaultdict(set); keys=collections.defaultdict(set)
 for job,fr,ar,ks in rows:
  jobs.append(job)
  need.update(fr)
  for key,choices in ar.items():arms[key].update(choices)
  for key,choices in ks.items():keys[key].update(choices)
 return jobs,need,arms,keys

def packets(rows):
 if not rows:return
 part=combine(rows)
 jobs,fr,ar,ks=part
 weight=0.190*len(ks)+0.070*len(ar)+1.3*len(fr)+0.00045*len(ks)*len(rows)
 if len(rows)==1 or weight<=1490 and len(rows)<=200:
  result=encode(minimize(part))
  yield result
  return
 # Keep adjacent jobs together. Split by the number of tests in each job.
 weights=[len(row[2])+40*len(row[1])+len(row[3])+100 for row in rows]
 t=sum(weights)//2
 i=1
 while i<len(rows)-1 and weights[i-1]<t:
  t-=weights[i-1];i+=1
 del part,jobs,fr,ar,ks
 yield from packets(rows[:i])
 yield from packets(rows[i:])

def generate(exe,tile,look=5):
 assert 0<=tile<15104
 y=116+2*(tile//256);z=2*(tile%256)
 cmd=[str(exe.resolve()),str(y),str(z),'6','2','6',str(look),'18']
 # A regular output file avoids background reader threads on Windows.
 with tempfile.TemporaryFile() as stream:
  r=subprocess.run(cmd,stdout=stream,stderr=subprocess.STDOUT,
                   creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
  stream.seek(0)
  raw=stream.read()
 if r.returncode:raise ValueError((tile,r.returncode,raw[-300:]))
 rows=list(parse(raw));del raw
 assert rows
 # Preserve the first eight rows of checked tiles in search order.
 # In the other rows, grouping nearby jobs by the low five bits
 # of the derivative increases sharing of candidate tests. The
 # kernel checks the same exhaustive address condition in either case.
 if tile>=2048:
  rows.sort(key=lambda t:(t[0][4]%32,t[0][2],t[0][0],t[0][4]))
 out=list(packets(rows))
 source=emit(out,tile)
 return source,[stats for _,stats in out]
