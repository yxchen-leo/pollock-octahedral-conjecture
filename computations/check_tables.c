/* Independent audit of the two C headers consumed by cover.c.
   An ordinary list of residues is used at each step. No shift-based
   square sums, packed rows or frequency assumptions enter this test. */
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
#ifdef HIGH
#include "local2.h"
#include "choices2.h"
#else
#include "local1.h"
#include "choices1.h"
#endif

typedef unsigned char Byte;
static Byte table[SIZE2][SIZE3];
static unsigned long long checks;
static void require(int test, int line) {
    if (!test) {printf("line %d failed\n",line); exit(10);}
}
#define MUST(x) require((x),__LINE__)

/* A target is kept if every lift is a sum of three squares with
   the scaled coefficients p[0], ..., p[2]. */
static void local(const int *p, int modulus, int step, Byte *accepted) {
    int here[4096], next[4096], sq[4096];
    Byte seen[4096];
    int count=1;
    here[0]=0;
    MUST(modulus<=4096 && modulus%step==0);
    for (int i=0;i<3;i++) {
        int n=0;
        for (int j=0;j<modulus;j++) seen[j]=0;
        for (int x=0;x<modulus;x++) {
            int a=(int)((long long)x*x*p[i]%modulus);
            if (!seen[a]) {seen[a]=1;sq[n++]=a;}
        }
        for (int j=0;j<modulus;j++) seen[j]=0;
        int s=0;
        for (int u=0;u<n;u++) for (int v=0;v<count;v++) {
            int a=sq[u]+here[v];
            if (a>=modulus) a-=modulus;
            if (!seen[a]) {seen[a]=1;next[s++]=a;}
        }
        count=s;
        for (int j=0;j<count;j++) here[j]=next[j];
    }
    for (int x=0;x<step;x++) {
        accepted[x]=1;
        for (int j=x;j<modulus;j+=step) if (!seen[j]) accepted[x]=0;
    }
}

static int entry(int i,int a,int b) {
    int r=form[i].row[a];
    MUST(r<NR && 0<b && b<2*SIZE3);
    return good[r][b];
}

int main(void) {
    MUST((int)(sizeof(inputs)/sizeof(inputs[0]))==NF);
    for (int b=0;b<2*SIZE3;b++) MUST(!good[0][b]);
    for (int i=0;i<NF;i++) {
        const Input *p=inputs+i;
        int s=0,d=0;
        for (int j=0;j<3;j++) {
            int f=p->f[j];
            MUST(0<f && f<=240 && form[i].f[j]==f);
            s+=f; d+=f*f*f;
        }
        MUST(s==form[i].E && d==form[i].D && form[i].a==p->f[0]);
        for (int a=0;a<SIZE2;a++) for (int b=0;b<SIZE3;b++) table[a][b]=0;
        MUST(p->num==1 || p->num==2);
        for (int k=0;k<p->num;k++) {
            Byte two[SIZE2],three[SIZE3],five[5];
            local(p->scaled[k],4096,SIZE2,two);
            local(p->scaled[k],2187,SIZE3,three);
            local(p->scaled[k],125,5,five);
            int mask=0;
            for (int c=0;c<5;c++) if (five[c]) mask+=1<<c;
            for (int a=0;a<SIZE2;a++) if (two[a])
                for (int b=0;b<SIZE3;b++) if (three[b]) table[a][b]|=mask;
        }
        /* Compare every full entry. Then verify every partial entry
           against its two or three immediate children. */
        for (int a=0;a<SIZE2;a++) for (int b=0;b<SIZE3;b++) {
            MUST(table[a][b]==entry(i,SIZE2+a,SIZE3+b)); checks++;
        }
        for (int step=SIZE2/2;step;step/=2)
            for (int a=0;a<step;a++) for (int b=SIZE3;b<2*SIZE3;b++) {
                MUST(entry(i,step+a,b)==(entry(i,2*step+a,b)&entry(i,3*step+a,b)));
                checks++;
            }
        for (int step=SIZE3/3;step;step/=3)
            for (int b=0;b<step;b++) for (int a=1;a<2*SIZE2;a++) {
                MUST(entry(i,a,step+b)==(entry(i,a,3*step+b)&entry(i,a,4*step+b)&
                                         entry(i,a,5*step+b)));
                checks++;
            }
    }
    printf("stage J=%d K=%d forms=%d compressed_rows=%d checks=%llu\n",J,K,NF,NR,checks);
    return 0;
}
