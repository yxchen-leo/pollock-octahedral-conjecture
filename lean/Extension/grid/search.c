/* Search hints for GridEngine. The geometric strip and bucket routines
   adapt computations/independent/verify_independent.c. All returned
   candidates are checked separately by the Lean kernel. */
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern void exit(int);
extern int atoi(const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef long long Z;
typedef unsigned long long Mask;
typedef __int128 Big;
_Static_assert(sizeof(int)==4 && sizeof(Z)==8 && sizeof(Big)==16, "widths");
typedef struct { int a,b,c,sum,cubes; unsigned short profile[511]; } Coeff;
#include "profiles.h"

#define ENSURE(x) do { if (!(x)) {printf("error %d\n",__LINE__); exit(1);} } while(0)
#define R 33554432
#define LIMIT 122683392
#define EPS 536870912
#define ALL5 ((1ULL<<50)-1)
#define MAX_B 13
#define LAST 18
#define MAX_LEVEL 18
#define PER_STRIP 16384
#define SLOT_COUNT 243
#define MAXLIST 768

static int pow3[LAST+1], inv2[14], invv[26], invperiod[14];
static Mask accept5[5][5][5][5][5][32];
static int small(int x,int y){return x<y?x:y;}
static int residue(Z x,int m){int v=(int)(x%m);return v<0?v+m:v;}
static int inverse(int x,int m){
    Z u=0,v=1,t=m,r=x;
    while(r){
        Z d=t/r,sv=u-d*v,sr=t-d*r;
        t=r;r=sr;u=v;v=sv;
    }
    ENSURE(t==1 && (u*x-1)%m==0);
    return residue(u,m);
}
static Big cube(int x){return (Big)x*x*x;}

/* Modulo 5 we take the sign of S and x together so S=1 or S=2.
   Compute the answer directly from the unfactored congruence. */
static void init(void){
    int m=1;
    for(int i=0;i<=LAST;i++){pow3[i]=m;m*=3;}
    ENSURE(pow3[LAST]==387420489);
    for(int i=0;i<=MAX_B;i++){
        inv2[i]=inverse(3*pow3[i],256);
        invperiod[i]=inverse(4,3*pow3[i]);
    }
    for(int d=0;d<=25;d++){
        invv[d]=inverse(1<<d,pow3[LAST]);
    }
    for(int v=1;v<5;v++)for(int q=1;q<5;q++)
    for(int j=0;j<5;j++)for(int u=0;u<5;u++)for(int d=0;d<5;d++){
        Mask *out=accept5[v][q][j][u][d];
        int id=0;
        for(int E=0;E<5;E++)for(int X=0;X<5;X++)for(int S=1;S<=2;S++){
            int W=S*inverse(v,5)%5;
            int c=-24*v*E+j*(1+6*X*X)-2*u*q-6*X*j*j*W+(2*j*j*j-4*d*q*q*q)*W*W;
            int target=residue(c*inverse(12*q,5),5);
            ENSURE((12*q*target-c)%5==0);
            for(int r=0;r<32;r++)if((r>>target)&1)out[r]|=1ULL<<id;
            ++id;
        }
        ENSURE(id==50 && out[31]==ALL5 && out[0]==0);
    }
}

/* For y0 <= y < y1 and z0 <= z < z1 the two worst corners of H3
   are (y0,z1-1) and (y1-1,z0). Search directly for bounds on J-z1
   and J-z0. This search is only a way to find possible witnesses:
   all accepted endpoint inequalities are tested afresh below. */
typedef struct {int form,depth,lo,hi;} Choice;
typedef struct {int y0,y1,used; Choice choices[PER_STRIP];} Strip;
static Strip strip[MAX_LEVEL+1][MAX_B+1];
typedef struct {int y0,y1,z0,z1;} Box;
static void make_strip(Strip *pool, Box box, int b){
    int y=box.y0,t=box.y1;
    Big bot=cube(y)-EPS,top=cube(t);
    pool->y0=y;pool->y1=t;pool->used=0;
    for(int i=0;i<FORMS;i++){
        const Coeff *f=coeff+i;
        for(int d=25;d>=0;--d){
            Z width=(Z)pow3[b]*(R>>d);
            if(width*f->c>LIMIT)break;
            int w=(int)width;
            Big lower=bot-2*cube(w)*f->cubes;
            if(lower<0)break;
            Big upper=top-2*cube(w)*f->cubes-6*cube(f->a*w);
            if(upper>lower)continue;
            int left=0,right=y;
            while(left<right){
                int mid=(left+right)/2;
                if(cube(y-mid)<=lower)right=mid;
                else left=mid+1;
            }
            int min_disp=left;
            left=0;right=y;
            while(left<right){
                int mid=(left+right+1)/2;
                if(cube(t-mid)>=upper)left=mid;
                else right=mid-1;
            }
            if(left<=min_disp)continue;
            ENSURE(pool->used<PER_STRIP);
            pool->choices[pool->used++]=(Choice){i,d,min_disp,left};
        }
    }
}
typedef struct {int fi,d,j0,steps;} Range;
typedef struct {int ready,n;Range ranges[PER_STRIP];} Column;
static Column column[MAX_B+1];
static Box current;
static int level;
static void prepare_column(int b){
    Column *box=column+b;
    Strip *pool=&strip[level][b];
    Box B=current;
    if(pool->y0!=B.y0 || pool->y1!=B.y1)make_strip(pool,B,b);
    box->ready=1;box->n=0;
    for(int i=0;i<pool->used;i++){
        Choice c=pool->choices[i];
        const Coeff *f=coeff+c.form;
        int grid=R>>c.depth;
        int j0=(B.z1+c.lo+grid-1)/grid;
        int jend=(B.z0+c.hi)/grid;
        j0+=residue(2*f->sum-j0,4);
        if(j0>jend)continue;
        int count=(jend-j0)/4;
        int minJ=j0*grid,maxJ=(j0+4*count)*grid,w=pow3[b]*grid;
        ENSURE(minJ>=B.z1 && maxJ<=B.y0+B.z0 && minJ<=maxJ);
        ENSURE((j0-2*f->sum)%4==0 && w>0 && w*f->c<=LIMIT && 53496602689536LL%w==0);
        Big pairs=2*(cube(f->a*w)+cube(f->b*w)+cube(f->c*w));
        ENSURE(cube(B.y0+B.z1-minJ)+pairs+EPS<=cube(B.y0));
        ENSURE(cube(B.y1)<=cube(B.y1+B.z0-maxJ)+pairs+6*cube(f->a*w));
        box->ranges[box->n++]=(Range){c.form,c.depth,j0,count};
    }
}

/* A bucket contains admissible shifts for a prescribed root prefix. */
typedef struct {int fi,d,j; const unsigned char *ok; const Mask *five;} Test;
typedef struct {int id,key,n; Test ts[MAXLIST];} Bucket;
static Bucket cache[MAX_B+1][SLOT_COUNT];
static int epoch,A2,known2;
static void add_test(Bucket *bucket,int j,int b,int d,const Coeff *f){
    int v=1<<d,q=pow3[b];
    Z num=(Z)j*A2-2LL*f->sum*q;
    int precision=small(known2,small(1+d,27-d)),two=1<<precision;
    ENSURE(num%4==0);
    int m2=residue((num/4)*inv2[b],two);
    ENSURE((12LL*q*m2-num)%(4*two)==0);
    int row=f->profile[two-1+m2];
    if(!row)return;
    ENSURE(row<PROFILES && bucket->n<MAXLIST);
    Test *z=bucket->ts+bucket->n++;
    z->j=j;z->d=d;z->fi=(int)(f-coeff);z->ok=outcome[row];
    z->five=accept5[v%5][q%5][j%5][f->sum%5][f->cubes%5];
}

static Bucket *select_tests(int b,int r){
    Bucket *bucket=&cache[b][r%SLOT_COUNT];
    if(bucket->id==epoch && bucket->key==r)return bucket;
    bucket->id=epoch;bucket->key=r;bucket->n=0;
    if(!column[b].ready)prepare_column(b);
    int q=pow3[b],period=3*q;
    for(int i=0;i<column[b].n;i++){
        Range c=column[b].ranges[i];
        const Coeff *f=coeff+c.fi;
        int want=residue((Z)r*(1<<c.d)+2LL*f->sum*q-c.j0,period);
        int n=residue((Z)want*invperiod[b],period);
        for(;n<=c.steps;n+=period)add_test(bucket,c.j0+4*n,b,c.d,f);
    }
    return bucket;
}


/* One token records a selected arm test. */
typedef struct {int f,j,b,d,k,cap,Y,P,r;} Token;
static Token list[1000000];
static int ns,unres;
static void record(const Test *p,int b,int cap,int Y,int P,int k,int r){
 ENSURE(ns<1000000);
 list[ns++]=(Token){p->fi,p->j,b,p->d,k,cap,Y,P,r};
}
static Mask fk[100000];static int frames;
static void framenote(int k,int a,int b,int c){ENSURE(frames<100000);fk[frames++]=(((Mask)k*244+a)*244+b)*244+c;}
static void commit(int lvl,Mask part){
 printf("J %d %d %d %d %d %d %d %llu\n",current.y0,current.z0,lvl,A2,known2,frames,ns,part);
 for(int i=0;i<frames;i++)printf("%llu\n",fk[i]);
 for(int i=0;i<ns;i++){
  Token p=list[i];
  printf("%d %d %d %d %d %d %d %d %d\n",p.f,p.d,p.b,p.j,p.cap,p.k,p.r,p.Y,p.P);
 }
}

/* Each of 3 roots is prolonged separately. H and P are known
   modulo 3^cap. All polynomial tests below are at the selected root. */
static int look,mu,limit,ops,net,budget,maxK;
static Mask query(int k,int r,int y,int P,int low,Mask missing,int take){
 Mask possibles[1024];const Test *items[1024];int ks[1024],cnt=0;Mask left=missing;
 int first=k>low?k-low:0;
 for(int b=first;b<=small(k,MAX_B);b++){
  int q=pow3[b],mu=k-b,m=pow3[mu],offset=(m-1)/2;
  Bucket *bank=select_tests(b,r%(3*q));
  for(int i=0;i<bank->n;i++){
   const Test *p=bank->ts+i;
   const Coeff *f=coeff+p->fi;
   int val=0;
   if(mu){
     Z Z0=((Z)p->j-((Z)r<<p->d))/q;
     int Z1=residue(Z0,3*m),Y=y%m,qv=(Z)(q%(3*m))*(invv[p->d]%(3*m))%(3*m);
     Z n=(Z)(Z1-2*f->sum)*P+6LL*Z1*Y*Y-6LL*qv*Z1*Z1*Y+2LL*qv*qv*((Z)Z1*Z1*Z1-2*f->cubes);
     ENSURE(n%3==0);
     int v=residue(n/3,m);while(v%4)v+=m;val=v/4;
   }
   int mask=p->ok[offset+val];
   Mask full=p->five[mask];
   if(missing&full){
    if(!take){missing&=~full;if(!missing)return 0;continue;}
    if((missing&full)==missing){
     record(p,b,low,y,P,k,r);
     return 0;
    }
    ENSURE(cnt<1024);
    possibles[cnt]=full;items[cnt]=p;ks[cnt++]=b;
    left&=~full;
   }
  }
 }
 if(!take)return missing;
 while(missing!=left){
   int pick=-1,score=0;
   for(int i=0;i<cnt;i++){
    Mask s=possibles[i]&missing;
    int v=0;while(s){s&=s-1;v++;}
    if(v>score){score=v;pick=i;}
   }
   ENSURE(pick>=0);
   record(items[pick],ks[pick],low,y,P,k,r);
   missing&=~possibles[pick];
 }
 return left;
}
static Mask unary(int k,int r,int Y,int P,int cap,Mask missing,int take){
 if(!missing || k>maxK || k>MAX_B+cap || ++ops>limit)return missing;
 Mask fail=query(k,r,Y,P,cap,missing,take);
 if(!fail || k==maxK || k==MAX_B+cap)return fail;
 Mask left=0;
 for(int i=0;i<3 && left!=fail;i++)
  left|=unary(k+1,r+3*pow3[k]*i,Y,P,cap,fail&~left,take);
 return left;
}
static int trsolve(int k,int a,int b,int c,Mask missing){
 if(++net>budget)return 0;
 if(!missing)return 1;
 int m=pow3[k],M=3*m;
 int H=(a+b+c)/3,P=residue(2LL*(a*b+b*c+c*a-3*H*H),M);
 int R3[3]={a,b,c};
 ENSURE((a+b+c)%3==0 && P%3==1);
 framenote(k,a,b,c);
 for(int x=0;x<3;x++){
  int y[3]={residue(H+x*m-a,M),residue(H+x*m-b,M),residue(H+x*m-c,M)};
  Mask need[3][3];
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)need[i][j]=missing;
  int fDepth=k+look;
  int maximum=k+1==mu?MAX_B+mu:small(fDepth,MAX_B+k+1);
  for(int depth=k+1;depth<=maximum;depth++){
    maxK=depth;
    int again=0;
    for(int u=0;u<3;u++)for(int t=0;t<3;t++){
      Mask wanted=0;
      for(int j=0;j<3;j++){
        int l=(6+x-t-j)%3;
        wanted|=need[u==0?t:j][u==1?t:(u==0?j:l)];
      }
      if(!wanted)continue;
      int r=R3[u]+M*t;
      ops=0;
      Mask f=unary(k+1,r,y[u],P,k+1,wanted,0);
      if(f!=wanted){
       ops=0;
       ENSURE(!unary(k+1,r,y[u],P,k+1,wanted&~f,1));
       for(int j=0;j<3;j++){
         int l=(6+x-t-j)%3;
         need[u==0?t:j][u==1?t:(u==0?j:l)]&=~(wanted&~f);
       }
      }
      if(f)again=1;
    }
    if(!again)break;
  }
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(need[i][j]){
    int l=(6+x-i-j)%3;
    if(k+1==mu || !trsolve(k+1,a+i*M,b+j*M,c+l*M,need[i][j]))return 0;
  }
 }
 return 1;
}
static int settle(Mask miss){
 for(int r=0;r<3 && miss;r++)miss=query(0,r,0,0,0,miss,1);
 return !miss || trsolve(0,0,1,2,miss);
}

/* Split a particularly long proof by the requested states at five. */
static void dispatch(int l,Mask states){
 if((ns<=9600 && frames<=240) || !(states&(states-1))){
  commit(l,states);
  return;
 }
 Mask x=0,y=0;int bit=0;
 for(int i=0;i<50;i++)if((states>>i)&1){
  if(bit)x|=1ULL<<i;else y|=1ULL<<i;
  bit^=1;
 }
 for(int i=0;i<2;i++){
  Mask req=i?x:y;
  net=ops=ns=frames=0;
  ENSURE(settle(req));
  dispatch(l,req);
 }
}
static int As[44],numA,coarse,maxlevel;
static Mask partition(Box B,int l,Mask wanted){
 current=B;level=l;
 for(int b=0;b<=MAX_B;b++)column[b].ready=0;
 Mask done=0;
 for(int bits=(l<=9?coarse:8);bits<=((l>=maxlevel || l>=9)?8:coarse);bits+=(bits==8?1:8-bits)){
  known2=bits;
  Mask bag=wanted&~done;
  for(int i=0;i<numA && bag;i++){
    if(!(bag>>i&1))continue;
    A2=As[i]%(2<<bits);
    Mask grp=0;for(int j=i;j<numA;j++)if(As[j]%(2<<bits)==A2)grp|=1ULL<<j;
    bag&=~grp;
    ++epoch;net=ops=ns=frames=0;
    if(settle(ALL5)){
      done|=grp;dispatch(l,ALL5);
    }
  }
 }
 if(wanted&~done){
   if(l==maxlevel){unres++;return done;}
   int y=(B.y0+B.y1)/2,z=(B.z0+B.z1)/2;
   Mask todo=wanted&~done;
   Mask m1=partition((Box){B.y0,y,B.z0,z},l+1,todo);
   Mask m2=partition((Box){B.y0,y,z,B.z1},l+1,todo);
   Mask m3=partition((Box){y,B.y1,B.z0,z},l+1,todo);
   Mask m4=partition((Box){y,B.y1,z,B.z1},l+1,todo);
   done|=m1&m2&m3&m4;
 }
 return done;
}
int main(int argc,char**argv){
 ENSURE(argc>=8);init();
 int used[512]={0};for(int i=0;i<512;i++)used[(1+6*i*i)%512]=1;
 for(int i=0;i<512;i++)if(used[i])As[numA++]=i;
 int y=atoi(argv[1]),z=atoi(argv[2]),l=atoi(argv[3]),side=atoi(argv[4]);coarse=atoi(argv[5]);look=atoi(argv[6]);maxlevel=atoi(argv[7]);mu=5;budget=50000;limit=60000;
 ENSURE(l==6 && side>=1 && side<=2 && y>=116 && y+side<=234 && z>=0 && z+side<=512);
 ENSURE(coarse==6 && look>=1 && look<=13 && maxlevel>=9 && maxlevel<=18);
 int w=R>>l;
 for(int i=y;i<y+side;i++)for(int j=z;j<z+side;j++){
  partition((Box){i*w,(i+1)*w,j*w,(j+1)*w},l,(1ULL<<numA)-1);
 }
 if(unres){printf("open %d\n",unres);return 1;}
 return 0;
}
