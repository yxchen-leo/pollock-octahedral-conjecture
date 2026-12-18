/* Second verification for Q(i) = P(i+1) - 1. Enumerate the sums of four directly, then inspect
   only gaps in that set. No use of the bit shifts in positive_five.c.
   cc -O3 -std=c11 positive_residuals.c -o positive_residuals */
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern void *calloc(unsigned long long, unsigned long long);
extern void free(void *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
#ifndef POWER
#define POWER 38
#endif
#if POWER < 23 || POWER > 40
#error "Power out of range"
#endif
typedef unsigned long long U;
typedef unsigned int I;
_Static_assert(~0U==4294967295U && ~0ULL==18446744073709551615ULL,"word sizes");
#define HIGH (1ULL<<POWER)
static U v[12510];
#define TEST 16000
static unsigned char mark6[TEST],mark7[TEST];
static I *four;
static int has4(I r){return (four[r/32]>>(r%32))&1;}
/* Additional four-term search when a shifted residual exceeds the table.
   Return only after finding an actual equality. */
static int extra_four(U r){
    int d=0;
    while(v[d+1]<=r)d++;
    for(;d>=0 && 4*v[d]>=r;d--){
        U x=r-v[d];
        int c=d;
        while(v[c]>x)c--;
        for(;c>=0 && 3*v[c]>=x;c--){
            U y=x-v[c];
            int l=0,h=c;
            while(l<=h){
                U z=v[l]+v[h];
                if(z==y)return 1;
                if(z<y)l++; else h--;
            }
        }
    }
    return 0;
}
int main(void){
    int last=0;
    while(v[last]<HIGH){
        if(last>=12500)return 1;
        U q=last+1;
        v[last+1]=v[last]+q*q+(q+1)*(q+1);
        last++;
    }
    U width=v[last]-v[last-1];
    if(2*width>=2000000000 || 2*width<=TEST)return 2;
    I bound=(I)(2*width);
    four=calloc(bound/32+1,sizeof(I));
    if(!four)return 3;
    U tuples=0;
    for(int a=0;4*v[a]<bound;a++){
        U x=v[a];
        for(int b=a;x+3*v[b]<bound;b++){
            U y=x+v[b];
            for(int c=b;y+2*v[c]<bound;c++){
                U z=y+v[c];
                for(int d=c;z+v[d]<bound;d++){
                    I r=(I)(z+v[d]);
                    four[r/32]|=1U<<(r%32);
                    ++tuples;
                }
            }
        }
    }
    I count=0;
    for(I r=0;r<width;r++)if(!has4(r))++count;
    I *holes=calloc(count+1,sizeof(I));
    if(!holes)return 4;
    I entries=0;
    for(I r=0;r<width;r++)if(!has4(r))holes[entries++]=r;
    if(entries!=count)return 5;
    int missing=0,maximum=-1;
    U visits=0,tries=0,extra=0;
    /* Exactly one greedy interval [v[k],v[k+1]) per n.
       If r=n-v[k] fails, try v[j]+four for j<k. */
    for(int k=0;k<last;k++){
        U len=(v[k+1]>HIGH?HIGH:v[k+1])-v[k];
        if(len>width)return 6;
        for(I h=0;h<count && holes[h]<len;h++){
            U n=v[k]+holes[h];
            int ok=0;
            ++visits;
            for(int j=k-1;j>=0 && n-v[j]<bound;j--){
                ++tries;
                if(has4((I)(n-v[j]))){ok=1;break;}
            }
            if(ok)continue;
            if(n>=TEST){
                for(int j=k-2;j>=0 && j>=k-9;j--){
                    if(n-v[j]<bound)continue;
                    extra++;
                    if(extra_four(n-v[j])){ok=1;break;}
                }
                if(ok)continue;
                printf("not established at %llu\n",n);return 7;
            }
            maximum=(int)n;
            ++missing;
        }
    }
    if(missing!=519 || maximum!=14168)return 8;
    /* Independent convolution on the small set. */
    for(I n=0;n<TEST;n++){
        int ok=0;
        for(int i=0;v[i]<=n;i++)if(has4(n-(I)v[i])){ok=1;break;}
        if(ok)for(int i=0;n+v[i]<TEST;i++)mark6[n+v[i]]=1;
    }
    int miss6=0,max6=-1;
    for(I n=0;n<TEST;n++){
        if(!mark6[n]){miss6++;max6=n;}
        else for(int i=0;n+v[i]<TEST;i++)mark7[n+v[i]]=1;
    }
    if(miss6!=147 || max6!=1502)return 9;
    int miss7=0,max7=-1;
    for(I n=0;n<TEST;n++)if(!mark7[n]){miss7++;max7=n;}
    if(miss7!=79 || max7!=243)return 10;
    printf("tuples=%llu width=%llu holes=%u visits=%llu tries=%llu extra=%llu\n",
           tuples,width,count,visits,tries,extra);
    printf("through %llu: 5 shifted terms missing=%d last=%d; 6 small missing=%d last=%d; 7 small missing=%d last=%d\n",
           HIGH-1,missing,maximum,miss6,max6,miss7,max7);
    free(holes);free(four);
    return 0;
}
