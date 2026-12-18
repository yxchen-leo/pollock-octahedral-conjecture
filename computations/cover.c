/* Exact finite cover for sums of seven octahedral numbers.
   See verify.py for the two passes and the interpretation of the output.
   Every branch is accepted only if all remaining residue classes pass.
   Work limits can cause subdivisions or residuals, never acceptance. */
#ifdef HIGH
#include "local2.h"
#else
#include "local1.h"
#endif
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern void exit(int);
extern int fflush(void *);
extern int getchar(void);
extern int atoi(const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
_Static_assert(sizeof(int)==4 && sizeof(long long)==8 && sizeof(__int128)==16,"word sizes");
typedef long long I;
typedef unsigned long long U;
#define NB 14
#define ND 26
#define MAXA 50000
#define ALL ((1ULL<<50)-1)
static int p3[19],mp,B,C,A2,mi2[NB],maxd;
static U mask5[3125][32];
typedef struct { int a,b,c,d,e,base; int row,m5; } Act;
typedef struct {int i,lo,hi,d;} Win;
static Win ws[NB][MAXA];
static int wc[NB],cnt[NB];
static Act terms[NB][MAXA];
static I nodes[20],growth[20],built[20],fails;
static int cap,work;

static inline int mod(I x,int m){x%=m;return x<0?(int)x+m:(int)x;}
static int inv(int a,int m){
    I b=m,u=1,v=0;
    while(b){int q=a/(int)b;I r=a%b;a=(int)b;b=r;r=u-q*v;u=v;v=r;}
    if(a!=1)exit(11);
    return mod(u,m);
}
static int lower(int a,int b){return a<b?a:b;}
static int higher(int a,int b){return a>b?a:b;}
/* Valid 2-adic precision after division by 4t. */
static int depth(int d){return lower(J,lower(C+d,27-d));}
static void setup(int top,int bits,int d){
    B=top;C=bits;maxd=d;
    if(B<0||d<0||B>=NB||B+K>18||d>ND||C>J)exit(12);
    p3[0]=1;for(int i=1;i<19;i++)p3[i]=p3[i-1]*3;
    mp=p3[B+K];
    for(int i=0;i<=B;i++)mi2[i]=inv(3*p3[i],SIZE2);
    for(int v=0;v<3125;v++){
        int a=v%5,b=v/5%5,c=v/25%5,d=v/125%5,e=v/625;
        U lut[5]={0};
        for(int n=0;n<50;n++){
            int l=n%5,g=n/25,h=n/5%5;
            lut[(a*l+b*g+c*h+d*h*h+e)%5]|=1ULL<<n;
        }
        for(int z=0;z<32;z++){
            U w=0;
            for(int h=0;h<5;h++)if(z>>h&1)w|=lut[h];
            mask5[v][z]=w;
        }
    }
}
/* All common denominators in the two real coordinates are powers of two. */
typedef __int128 Wide;
#define GRID 25
#define ONE (1LL<<GRID)
#define TINY ((Wide)1<<(3*GRID-46))
#define MAXSPAN 24576
#define LEVELS 18
typedef struct { int i,d; I low,high; } Span;
typedef struct { I Y; int n; Span t[MAXSPAN]; } Slab;
static Slab slabs[LEVELS][NB];
static int level;
static I Y,Z,side;
static int vi3[27],vi3s[27],vi5[27],qi5[NB],u4;
static void inverses(void){
    u4=inv(4,mp);
    for(int i=0;i<=maxd;i++){
        vi3[i]=inv(1<<i,mp);
        int w=inv(1<<i,mp*3);
        vi3s[i]=mod((I)w*w,mp*3);
        vi5[i]=inv((1<<i)%5,5);
    }
    for(int i=0;i<=B;i++)qi5[i]=inv(p3[i]%5,5);
}
static inline Wide cube(I x){return (Wide)x*x*x;}
/* No floating point. Compare cubes on the grid of denominator 2^25. */
static I floor_cube(Wide x){
    if(x<0 || x>cube(4*ONE))exit(32);
    I l=0,h=4*ONE+1;
    while(l+1<h){
        I t=(l+h)/2;
        if(cube(t)<=x)l=t;else h=t;
    }
    return l;
}
static void build(int b,Slab *slab){
    int n=0;
    I yl=Y,yh=Y+side;
    Wide bot=cube(yl)-TINY,top=cube(yh);
    for(int d=0;d<=maxd;d++){
        I w=(I)p3[b]<<(GRID-d);
        if(w>=2*ONE)continue;
        Wide w3=cube(w);
        for(int i=0;i<NF;i++){
            const Form *f=form+i;
            Wide base=2*w3*f->D;
            Wide off=6*w3*f->a*f->a*f->a;
            if(base>bot || off < 3*(Wide)side*side*side)continue;
            Wide h=top-base-off;
            I high=h<=0?yl:yh-1-floor_cube(h-1);
            if(high>yl)high=yl;
            if(high<side)continue;
            I low=yl-floor_cube(bot-base);
            if(low+side>high)continue;
            if(n>=MAXSPAN)exit(34);
            slab->t[n++]=(Span){i,d,low,high};
        }
    }
    slab->Y=Y;slab->n=n;
}
/* Test both endpoints again after generating each range of j.
   Cube comparisons are exact. The unrounded right endpoint need
   not itself have the required residue modulo four. */
static void bounds(Win w,int b){
    const Form *f=form+w.i;
    I low=((I)w.lo<<(GRID-w.d))-Z-side;
    I high=((I)w.hi<<(GRID-w.d))-Z;
    I alpha=(I)p3[b]<<(GRID-w.d);
    if((w.lo-2*f->E)%4 || w.lo>w.hi)exit(80);
    if(low<0||low>high||high>Y||alpha>=2*ONE)exit(81);
    Wide bot=cube(Y)-cube(Y-low),top=cube(Y+side)-cube(Y+side-high);
    for(int t=0;t<3;t++){
        I c=alpha*f->f[t];
        bot-=2*cube(c);top-=2*cube(c);
    }
    if(bot<TINY||top>6*cube(alpha*f->a))exit(82);
}
static void window(int b){
    Slab *s=&slabs[level][b];
    if(s->Y!=Y)build(b,s);
    int n=0;
    for(int k=0;k<s->n;k++){
        Span t=s->t[k];
        int shift=GRID-t.d;
        int j=(int)((Z+side+t.low+(1LL<<shift)-1)>>shift);
        int last=(int)((Z+t.high)>>shift);
        j+=mod(2*form[t.i].E-j,4);
        if(j>last)continue;
        if(n>=MAXA)exit(35);
        ws[b][n]=(Win){t.i,j,last,t.d};
        bounds(ws[b][n++],b);
    }
    wc[b]=n;
}

#ifdef GROUPED
#include "grouped.h"
#else
#include "direct.h"
#endif
static I boxes[LEVELS],hits[LEVELS],aborts[LEVELS],calls;
static int resmax,numA,slimit,tmax;
static int Aval[64];
static U check_box(int l,I y,I z,U active){
    level=l;Y=y;Z=z;
    side=ONE>>l;
    for(int i=0;i<=B;i++)wc[i]=-1;
    U remaining=active;
    for(int a=0;a<numA;a++)if((active>>a)&1){
        boxes[l]++;A2=Aval[a];work=0;
        miss_num=0;
        cap=l==resmax?tmax:slimit;
        int ok=solve(0,0,0,0,ALL);
        calls+=work;
        if(ok){
            hits[l]++;remaining^=1ULL<<a;
        }else if(!miss_num)aborts[l]++;
    }
    return remaining;
}
static void visit(int l,I y,I z,U active){
    U left=check_box(l,y,z,active);
    if(!left)return;
    if(l==resmax){
        printf("U %d %lld %lld %llu\n",l,y,z,left);
        for(int i=0;i<numA;i++)if((left>>i)&1)fails++;
        return;
    }
    I step=ONE>>(l+1);
    for(int dy=0;dy<2;dy++)for(int dz=0;dz<2;dz++)
        visit(l+1,y+step*dy,z+step*dz,left);
}
static void status(int y){
    printf("S %d %lld %lld",y,calls,fails);
    for(int l=6;l<=resmax;l++)
        printf(" %lld/%lld/%lld",boxes[l],hits[l],aborts[l]);
    printf("\n");fflush(0);
}
static void register_derivatives(void){
    int done[2*SIZE2]={0};
    for(int i=0;i<2*SIZE2;i++)done[(1+6*i*i)%(2*SIZE2)]=1;
    printf("A");
    for(int i=0;i<2*SIZE2;i++)if(done[i]){
        if(numA>=63)exit(38);
        Aval[numA++]=i;printf(" %d",i);
    }
    printf("\n");
}

#ifndef HIGH
int main(int argc,char**argv){
    if(argc!=8)return 1;
    setup(atoi(argv[1]),1,atoi(argv[2]));
    if(B<0 || maxd<1 || maxd>25 || J<1 || J>8 || K<1 || K>5)exit(36);
    inverses();
    resmax=atoi(argv[3]);slimit=atoi(argv[4]);tmax=atoi(argv[5]);
    int from=atoi(argv[6]),to=atoi(argv[7]);
    if(B!=10||maxd!=24||resmax!=9|| resmax>=LEVELS || from<116 || to>234 || to<=from || slimit<=0 || tmax<=0)exit(37);
    register_derivatives();
    U full=(1ULL<<numA)-1;
    for(int y=from;y<to;y++){
        for(int z=0;z<512;z++)
            visit(6,y*(ONE>>6),z*(ONE>>6),full);
        status(y);
    }
    for(int i=0;i<=B+K;i++)printf("K %d %lld %lld %lld\n",i,nodes[i],growth[i],built[i]);
    return fails?2:0;
}

#else
static I readi(void){
    int x=getchar();
    while(x>=0&&x<=32)x=getchar();
    if(x<0)return -1;
    I a=0;
    while(x>32){
        if(x<'0'||x>'9'||a>=((I)1<<58))exit(70);
        a=10*a+x-'0';x=getchar();
    }
    return a;
}
int main(int argc,char**argv){
    if(argc!=7)return 1;
    setup(atoi(argv[1]),1,atoi(argv[2]));
    if(B<0 || maxd<1 || maxd>25 || J<1 || J>8 || K<1 || K>5)exit(36);
    inverses();
    resmax=atoi(argv[3]);slimit=atoi(argv[4]);tmax=atoi(argv[5]);
    int old=atoi(argv[6]);
    if(B!=13||maxd!=25||resmax!=17||resmax>=LEVELS||old<1||old>J||slimit<=0||tmax<=0)exit(37);
    register_derivatives();
    int n=0;
    while(1){
        int l=(int)readi();if(l<0)break;
        I y=readi(),z=readi(),a=readi();
        if(l!=9||old!=6||l>resmax||y<ONE||y+(ONE>>l)>4*ONE||z<0||z+(ONE>>l)>8*ONE||a<0||a>=(2LL<<old))exit(71);
        if(y%(ONE>>l) || z%(ONE>>l))exit(73);
        U goal=0;
        for(int i=0;i<numA;i++)if(Aval[i]%(2<<old)==a)goal|=1ULL<<i;
        if(!goal)exit(72);
        visit(l,y,z,goal);
        n++;if(n%100==0)fflush(0);
    }
    status(n);
    for(int i=0;i<=B+K;i++)printf("K %d %lld %lld %lld\n",i,nodes[i],growth[i],built[i]);
    return fails?2:0;
}

#endif
