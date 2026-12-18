/* A finite proof of Octahedral.H3 on a y strip, using signed units at
   3 and 5 and fixed-pair local criteria computed by independent.py.
   Every numeric coordinate of a box is an INTEGER. The upper ends
   are excluded. All reported failures, including budget stops, have to
   be resolved in subboxes or the program returns nonzero. */
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern void exit(int);
extern int atoi(const char *);
extern int fflush(void *);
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

static int pow3[LAST+1], inv2[14], invv[26], invv2[26], invperiod[14];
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
        invv2[d]=residue((Z)invv[d]*invv[d],pow3[LAST]);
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

/* At three write S=1+3t, after a possible simultaneous sign change of
   S and X. Store q*M as a polynomial evaluated on
      1, E, X^2, X*S and t(2+3t).
   Its coefficients are integral at three even before imposing q|q*M. */
typedef struct {int c,e,x2,xs,t2; const unsigned char *ok; const Mask *five;} Test;
typedef struct {int id,key,n; Test ts[MAXLIST];} Bucket;
static Bucket cache[MAX_B+1][SLOT_COUNT];
static Bucket *active[MAX_B+1][3];
static int epoch,A2,known2;
static Z made[MAX_B+1],calls[LAST+1],entered[LAST+1],stops,successes,boxes;
static int used,max_items;
static inline int rem_big(Big u,int m){return residue((Z)(u%m),m);}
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
    int m=pow3[b+5],isq=invv2[d]%m,iv=invv[d]%m;
    Big delta=cube(j)-2*cube(q)*f->cubes;
    Big numer=((Big)j-2LL*f->sum*q)*v*v+2*delta;
    ENSURE(numer%3==0);
    int x=residue((Z)rem_big(numer/3,m)*isq,m);
    while(x%4)x+=m;
    z->c=x/4;
    z->e=residue(-2*v,m);
    z->x2=(j/2)%m;
    z->xs=residue((-(Z)(j/2)*j%m)*iv,m);
    int t=residue((Z)rem_big(delta,m)*isq,m);
    z->t2=(t+(t%2)*m)/2;
    z->ok=outcome[row];
    z->five=accept5[v%5][q%5][j%5][f->sum%5][f->cubes%5];
    made[b]++;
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
    if(max_items<bucket->n)max_items=bucket->n;
    return bucket;
}

/* A root is only a filter. Every candidate consumed by the traversal
   must satisfy the quotient test in cover() regardless of this filter. */
static void next_roots(int k,int E,int X,int t,const int old[3],int roots[3]){
    if(!k){
        for(int c=0;c<3;c++)roots[c]=c;
        return;
    }
    int m=pow3[k],md=3*m,S=1+3*t;
    for(int c=0;c<3;c++){
        int r=old[c];
        Z u=X-(Z)S*r%md;
        Z v=-24LL*E+r+2LL*r*(((Z)X*X+X*u+u*u)%md);
        ENSURE(v%m==0);
        roots[c]=r+m*residue(-(v/m),3);
    }
}

/* Cover all higher digits for the 50 currently relevant states at five.
   Descending one level replaces each survivor by all 27 extensions. */
static int allowance;
static int cover(int k,int E,int X,int t,Mask missing,const int old[3]){
    calls[k]++;
    if(++used>allowance)return 0;
    int m=pow3[k];
    int xx=residue((Z)X*X,m),xs=residue((Z)X*(1+3*t),m);
    int tt=residue((Z)t*(2+3*t),m),roots[3]={0,0,0};
    for(int b=(k<5?0:k-5);b<=small(k,MAX_B);b++){
        int q=pow3[b],offset=(pow3[k-b]-1)/2;
        if(k==b)next_roots(k,E,X,t,old,roots);
        for(int c=0;c<3;c++){
            if(k==b)active[b][c]=select_tests(b,roots[c]);
            Bucket *bank=active[b][c];
            ENSURE(bank->id==epoch && bank->key%3==c);
            for(int i=0;i<bank->n;i++){
                const Test *p=bank->ts+i;
                Z answer=p->c+(Z)p->e*E+(Z)p->x2*xx+(Z)p->xs*xs+(Z)p->t2*tt;
                int val=(int)(answer%m);
                ENSURE(val%q==0);
                int mask=p->ok[offset+val/q];
                missing&=~p->five[mask];
                if(!missing)return 1;
            }
        }
    }
    entered[k]++;
    if(k==LAST)return 0;
    for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)
        if(!cover(k+1,E+a*m,X+b*m,t+c*m,missing,roots))return 0;
    return 1;
}

/* The 44 actual residues of 1+6X^2 modulo 512 are the outer cases.
   A box may group classes if its tests only consult the shared bits. */
static int chosen[44],count2;
static Mask coarse[128];
static Z passed_area[44],tried[MAX_LEVEL+1][2],passed[MAX_LEVEL+1][2],open_count;

static void derivative_classes(void){
    int mark[512]={0};
    for(int x=0;x<512;x++)mark[(1+6*x*x)%512]=1;
    for(int i=0;i<512;i++)if(mark[i]){
        ENSURE(count2<44);
        coarse[i%128]|=1ULL<<count2;
        chosen[count2++]=i;
    }
    ENSURE(count2==44);
}
static int test(Box B,int l,Mask group,int residue2,int bits,int budget){
    known2=bits;A2=residue2;used=0;allowance=budget;
    ENSURE(epoch<2000000000);
    ++epoch;++boxes;tried[l][bits==8]++;
    if(!cover(0,0,0,0,ALL5,0)){
        if(used>allowance)stops++;
        return 0;
    }
    ++successes;
    passed[l][bits==8]++;
    for(int j=0;j<count2;j++)if(group>>j&1){
        ENSURE(chosen[j]%(2<<bits)==residue2);
        passed_area[j]+=(Z)(B.y1-B.y0)*(B.z1-B.z0);
    }
    return 1;
}
static void partition(Box B,int l,Mask want){
    ENSURE(l>=6 && l<=MAX_LEVEL && B.y1-B.y0==(R>>l) && B.z1-B.z0==(R>>l));
    current=B;level=l;
    for(int b=0;b<=MAX_B;b++)column[b].ready=0;
    if(l<=9){
        int budget=(l==9?35000:6500);
        for(int a=0;a<128;a++)if(coarse[a]&want){
            Mask group=coarse[a]&want;
            if(test(B,l,group,a,6,budget))want&=~group;
        }
    }
    if(l>=9){
        int budget=(l<14?145000:750000);
        for(int j=0;j<count2;j++)if(want>>j&1){
            Mask group=1ULL<<j;
            if(test(B,l,group,chosen[j],8,budget))want&=~group;
        }
    }
    if(!want)return;
    if(l==MAX_LEVEL){
        ++open_count;
        printf("unresolved %d %d %d %llu\n",l,B.y0,B.z0,want);
        return;
    }
    int y=(B.y0+B.y1)/2,z=(B.z0+B.z1)/2;
    partition((Box){B.y0,y,B.z0,z},l+1,want);
    partition((Box){B.y0,y,z,B.z1},l+1,want);
    partition((Box){y,B.y1,B.z0,z},l+1,want);
    partition((Box){y,B.y1,z,B.z1},l+1,want);
}
int main(int argc,char **argv){
    ENSURE(argc==2);
    int label=atoi(argv[1]);
    ENSURE(label>=116 && label<234);
    init();derivative_classes();
    int width=R/64,y=label*width;
    for(int z=0;z<8*R;z+=width)
        partition((Box){y,y+width,z,z+width},6,(1ULL<<count2)-1);
    printf("row %d %d %d %lld %lld %lld %d %lld\n",
           label,y,y+width,boxes,successes,stops,max_items,open_count);
    for(int j=0;j<count2;j++){
        printf("area %d %lld\n",chosen[j],passed_area[j]);
        if(!open_count)ENSURE(passed_area[j]==(Z)width*(8*R));
    }
    for(int i=6;i<=MAX_LEVEL;i++)
        printf("level %d %lld %lld %lld %lld\n",i,tried[i][0],passed[i][0],tried[i][1],passed[i][1]);
    for(int i=0;i<=LAST;i++)
        printf("node %d %lld %lld %lld\n",i,calls[i],entered[i],i>MAX_B?0:made[i]);
    return open_count?2:0;
}
