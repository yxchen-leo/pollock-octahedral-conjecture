/* Differential test driver. Only used on a generated stream of cases. */
#define main full_program
#include "verify_independent.c"
#undef main
#ifdef SMALL_CRT
extern int getchar(void);
#endif
static int readnum(void){
    int c=getchar(),r=0;
    while(c>=0 && c<=32)c=getchar();
    if(c<0)return -1;
    do{
        ENSURE(c>='0' && c<='9' && r<=100000000);
        r=10*r+c-'0';
        c=getchar();
    }while(c>32);
    return r;
}
int main(void){
    init();
    for(;;){
        int fi=readnum();
        if(fi<0)break;
        int b=readnum(),d=readnum(),j=readnum(),k=readnum();
        known2=readnum();A2=readnum();
        int t=readnum(),X=readnum(),E=readnum(),state=readnum();
        ENSURE(fi<FORMS && b>=0 && b<=13 && d>=0 && d<=25 && k>=b && k<=b+5);
        ENSURE(state>=0 && state<50);
        Bucket *pool=&cache[b][0];
        pool->n=0;
        add_test(pool,j,b,d,coeff+fi);
        if(!pool->n){
            printf("skip\n");
            continue;
        }
        const Test *p=pool->ts;
        int m=pow3[k],q=pow3[b];
        int xx=residue((Z)X*X,m),xs=residue((Z)X*(1+3*t),m),tt=residue((Z)t*(2+3*t),m);
        Z answer=p->c+(Z)p->e*E+(Z)p->x2*xx+(Z)p->xs*xs+(Z)p->t2*tt;
        int v=(int)(answer%m);
        ENSURE(v%q==0);
        int five=-1;
        for(int i=0;i<5;++i)if((p->five[1<<i]>>state)&1){
            ENSURE(five==-1);five=i;
        }
        ENSURE(five>=0);
        int ms=p->ok[(pow3[k-b]-1)/2+v/q];
        int prev[3]={0,1,2};
        for(int r=1;r<=b;r++){
            int roots[3];
            next_roots(r,E%pow3[r],X%pow3[r],t%pow3[r],prev,roots);
            for(int y=0;y<3;y++)prev[y]=roots[y];
        }
        int root=residue(((Z)j-2LL*coeff[fi].sum*q)*inverse(1<<d,3*q),3*q);
        ENSURE(prev[root%3]==root);
        int row=0;
        while(row<PROFILES && p->ok!=outcome[row])++row;
        ENSURE(row<PROFILES);
        printf("%d %d %d %d %d\n",row,v/q,five,ms,
               (int)((p->five[ms]>>state)&1));
    }
    return 0;
}
