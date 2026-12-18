/* Prove coverage of a finite interval by 5 shifted octahedral numbers Q(i) = P(i+1) - 1.
   Standard C11, 64-bit unsigned long long required.
   Example: cc -std=c11 -O3 positive_five.c -o positive_five
   All bit indices are little-endian within a word. No input files. */
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern void *calloc(unsigned long long, unsigned long long);
extern void free(void *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned long long U;
_Static_assert(~0ULL == 18446744073709551615ULL,"64-bit unsigned required");
#ifndef POWER
#define POWER 38
#endif
#ifndef WINDOW
#define WINDOW 28
#endif
#if POWER < 18 || POWER > 40 || WINDOW < 17 || WINDOW > 30
#error "Unsupported test sizes"
#endif
#define LIM (1ULL<<POWER)
#define WIN (1ULL<<WINDOW)
#define WORDS (WIN>>6)
#define SMALL 16384
#define CAP 12500
static U a[CAP+1];
static unsigned char low[8][SMALL];
static U oct(U i){ i++;return (2*i*i+1)*i/3-1; }
static void mark(U *v,U k){ v[k>>6] |= 1ULL<<(k&63); }
static int bit(const U *v,U k){return (int)((v[k>>6]>>(k&63))&1);}

/* Bit j is set precisely if x+j-a belongs to the indicated finite set.
   A word beyond WIN is zero, and the allocation has a final zero word. */
static U sample(const U *v,U x,U a0){
    if(x<a0)return a0-x<64?v[0]<<(a0-x):0;
    U r=x-a0;
    if(r>=WIN)return 0;
    U q=r>>6,s=r&63;
    return (v[q]>>s) | (s?v[q+1]<<(64-s):0);
}
static int backup(const U *three,U n,int i){
    for(;i>=0;i--){
        if(a[i]>n)continue;
        if(n-a[i]>=WIN*2 && a[i]<n/2)break;
        U r=n-a[i];
        if(r>a[i] && r-a[i]>=WIN)break;
        for(int j=i;j>=0;j--){
            if(a[j]>r)continue;
            if(r-a[j]>=WIN)break;
            if(bit(three,r-a[j]))return 1;
        }
    }
    return 0;
}
int main(void){
    int count=0;
    for(int i=0;i<=CAP;i++){
        a[i]=oct((U)i);
        if(i && a[i]-a[i-1] != 2ULL*i*(i+1)+1) return 1;
        if(a[i]<LIM || a[i]<WIN) count++;
    }
    if(count>=CAP || a[count]<LIM || a[count]<WIN)return 2;
    low[0][0]=1;
    for(int k=1;k<=7;k++){
        for(int i=0;a[i]<SMALL;i++)
            for(U n=a[i];n<SMALL;n++)
                low[k][n]|=low[k-1][n-a[i]];
        int missing=0,last=-1;
        for(int n=0;n<SMALL;n++)if(!low[k][n]){missing++;last=n;}
        if(k>=5)printf("small k=%d missing=%d last=%d\n",k,missing,last);
        if((k==5 && (last!=14168 || missing!=519))||(k==6 && (last!=1502 || missing!=147))||(k==7 && (last!=243 || missing!=79))) return 3;
    }
    U *three=(U*)calloc(WORDS+1,sizeof(U)),*four=(U*)calloc(WORDS+1,sizeof(U));
    if(!three || !four)return 4;
    U triples=0;
    for(int i=0;a[i]<WIN;i++)
    for(int j=0;j<=i && a[i]+a[j]<WIN;j++)
    for(int k=0;k<=j && a[i]+a[j]+a[k]<WIN;k++){
        mark(three,a[i]+a[j]+a[k]);triples++;
    }
    for(int i=0;a[i]<WIN;i++){
        U q=a[i]>>6,s=a[i]&63;
        for(U j=q;j<WORDS;j++){
            U t=three[j-q];
            four[j]|=t<<s;
            if(s && j+1<WORDS)four[j+1]|=t>>(64-s);
        }
    }
    for(U x=0;x<SMALL;x++)if(bit(three,x)!=low[3][x] || bit(four,x)!=low[4][x])return 5;
    U calls=0,backups=0;
    int i=0;
    for(U x=0;x<LIM;x+=64){
        while(a[i+1]<=x+63)i++;
        U m=0;
        for(int j=i;j>=0 && m!=~0ULL;j--){
            if(x>=a[j]+WIN)break;
            m|=sample(four,x,a[j]);calls++;
        }
        if(x<SMALL){
            for(int j=0;j<64;j++)if(((m>>j)&1)!=low[5][x+j])return 6;
        }else if(m!=~0ULL){
            for(int j=0;j<64;j++)if(!((m>>j)&1)){
                backups++;
                if(!backup(three,x+j,i)){
                    printf("uncovered by this search at %llu\n",x+j);return 7;
                }
            }
        }
    }
    printf("triples=%llu samples=%llu backups=%llu\n",triples,calls,backups);
    printf("verified 5 shifted terms from 14169 through %llu, 6 and 7 shifted small checks passed\n",LIM-1);
    free(three);free(four);
    return 0;
}
