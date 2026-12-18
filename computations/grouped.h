/* Use a common denominator for T:
   12 v^2 T = 3 v^3 L + 3 v^2 (j-2 E q) G - 6 v j^2 H
              + 6 v^2 j H^2 + v^2(j-2 E q) + 2 (j^3 - 2 D q^3).
   All polynomial coefficients are divisible by 3 before reducing.
   The 5-adic coefficient vector is that of T/q. */
static void term(int b,int j,int d,const Form *f){
    int q=p3[b],v=1<<d;
    int bits=depth(d),modulus=1<<bits;
    I num=(I)j*A2-2LL*q*f->E;
    if(num%4)exit(61);
    int index=mod((num/4)*mi2[b],modulus);
    if((12LL*q*index-num)%(4*modulus))exit(62);
    int row=f->row[modulus+index];
    if(row<0||row>=NR)exit(59);
    if(!row)return;
    if(cnt[b]>=MAXA)exit(22);
    Act *o=&terms[b][cnt[b]++];
    I m=mp;
    int mm=(int)(m*3);
    I diff=(I)j-2LL*q*f->E;
    I jj=((I)j*j)%mm,qq=((I)q*q)%mm,vv=((I)v*v)%mm;
    int tail=mod(vv*(diff%mm)+2*(jj*j-2LL*f->D*(qq*q%mm)),mm);
    if(tail%3)exit(63);
    I z=mod((I)u4*vi3s[d],mp);
    o->a=mod(z*(vv*v%m),mp);
    o->b=mod(z*(vv*(diff%m)%m),mp);
    o->c=mod(-2*z*(jj*v%m),mp);
    o->d=mod(2*z*(vv*j%m),mp);
    o->e=mod(z*(tail/3),mp);
    o->base=q;o->row=row;
    int t=j%5,w=q%5,s=v%5;
    I mul=mod(3LL*vi5[d]*vi5[d]*qi5[b],5);
    int a=mod(mul*3*s*s*s,5),g=mod(mul*3*s*s*diff,5);
    int h=mod(-mul*6*s*t*t,5),sq=mod(mul*6*s*s*t,5);
    int e=mod(mul*(s*s*diff+2LL*(t*t*t-2LL*f->D*w*w*w)),5);
    o->m5=a+5*(g+5*(h+5*(sq+5*e)));
}
/* For b>0, make a bank of candidate terms once per depth b-1
   prefix. A term is indexed by r=j/v mod 3 and the required next
   digit w_r. Descendants keep the same bank and their selected digit. */
typedef struct { int head[9][3],digit[9]; } Bank;
static Bank bank[NB];
static int link[NB][MAXA];
typedef struct { U no[9][3]; U pending; } Masks;
static inline int done_row(Masks *m,int r){
    m->pending&=~(m->no[r][0]&m->no[r][1]&m->no[r][2]);
    return !m->pending;
}
static inline U accepted(const Act *o,int index){
    return mask5[o->m5][good[o->row][index]];
}
static int target(const Act *o,int md,int l,int g,int h,int hh){
    return (int)(((I)o->a*l+(I)o->b*g+(I)o->c*h+(I)o->d*hh+o->e)%md);
}
static int initial(U *left){
    if(wc[0]<0)window(0);
    cnt[0]=0;
    for(int r=0;r<9;r++)bank[0].head[r][0]=-1,bank[0].digit[r]=0;
    for(int w=0;w<wc[0];w++){
        Win z=ws[0][w];
        for(int j=z.lo;j<=z.hi;j+=4){
            int i=cnt[0];
            term(0,j,z.d,form+z.i);
            if(cnt[0]==i)continue;
            Act *o=&terms[0][i];
            int r=(j%3)*((1<<z.d)%3)%3+3*((2*form[z.i].E%3)*((1<<z.d)%3)%3);
            link[0][i]=bank[0].head[r][0];bank[0].head[r][0]=i;
            *left&=~accepted(o,1);
            if(!*left)return 1;
        }
    }
    built[0]+=cnt[0];return 0;
}
static int recheck(int k,int l,int g,int h,int hh,Masks *m){
    int md=p3[k+1],low=higher(0,k+1-K),top=lower(B,k);
    for(int b=low;b<=top;b++){
        Bank *t=bank+b;
        int s=p3[k+1-b],step=s/3;
        for(int r=0;r<(b?3:9);r++){
            U *nn=m->no[r];
            for(int i=t->head[r][t->digit[r]];i>=0;i=link[b][i]){
                Act *o=&terms[b][i];
                int val=target(o,md,l,g,h,hh);
                if(val%p3[b])exit(50);
                int idx=val/p3[b];
                int a=idx%step,c=idx/step;
                int mul=o->a%3;
                nn[0]|=accepted(o,s+idx);
                nn[1]|=accepted(o,s+a+step*((c+mul)%3));
                nn[2]|=accepted(o,s+a+step*((c+2*mul)%3));
                if(done_row(m,r))return 1;
            }
        }
    }
    return 0;
}
static void root3(int k,int l,int g,int h,int *rr){
    for(int r=0;r<3;r++){
        int y=r;
        for(int t=1;t<k;t++){
            int q=p3[t+1],hh=mod((I)h*h,q),yy=mod((I)y*y,q);
            int val=mod(3LL*l+y*(1LL+3LL*g+6LL*hh)-6LL*h*yy+2LL*y*yy,q);
            if(val%p3[t])exit(51);
            y+=((3-val/p3[t])%3)*p3[t];
        }
        rr[r]=y;
    }
}
static int fresh(int k,int l,int g,int h,int hh,Masks *m){
    if(k>=B)return 0;
    int b=k+1,q=p3[k],md=3*q,rr[3];
    if(wc[b]<0)window(b);
    cnt[b]=0;
    Bank *t=bank+b;
    for(int r=0;r<3;r++)for(int c=0;c<3;c++)t->head[r][c]=-1;
    if(k)root3(k+1,l,g,h,rr);
    for(int i=0;i<wc[b];i++){
        Win z=ws[b][i];
        int v=1<<z.d;
        for(int s=0;s<(k?3:1);s++){
            int start=z.lo;
            if(k)start+=4*mod(((I)rr[s]*v-z.lo)%md*u4,md);
            for(int j=start;j<=z.hi;j+=4*(k?md:1)){
                int ix=cnt[b];
                term(b,j,z.d,form+z.i);
                if(ix==cnt[b])continue;
                Act *o=&terms[b][ix];
                int r=k?s:((j%3)*(v%3))%3;
                int a=target(o,md,l,g,h,hh);
                if(a%q)exit(52);
                int digit=((3-a/q)*(v%3))%3;
                link[b][ix]=t->head[r][digit];t->head[r][digit]=ix;
                m->no[r][digit]|=accepted(o,1);
                if(done_row(m,r))return 1;
            }
        }
    }
    built[b]+=cnt[b];return 0;
}
static int miss_num;
static int grouped(int k,int l,int g,int h,U left){
    int q=p3[k];
    if(++work>cap)return 0;
    nodes[k]++;
    if(k==B+K){
        miss_num=1;
        return 0;
    }
    int hh=mod((I)h*h,3*q);
    Masks m={.pending=left};
    if(recheck(k,l,g,h,hh,&m))return 1;
    if(fresh(k,l,g,h,hh,&m))return 1;
    growth[k]++;
    for(int s=0;s<=2;s++)for(int t=0;t<=2;t++)for(int a=0;a<=2;a++){
        int idx[9];
        U next=m.pending;
        for(int c=0;c<9;c++){
            int r=c%3;
            idx[c]=mod(a+(r-c/3)*t+(4*(h%3)*r-2*r*r)*s+2*r*(q%3)*s*s,3);
            next&=~m.no[c][idx[c]];
        }
        if(!next)continue;
        if(k<B)for(int r=0;r<3;r++)bank[k+1].digit[r]=idx[r];
        if(!grouped(k+1,l+q*a,g+q*t,h+q*s,next))return 0;
    }
    return 1;
}
static int solve(int k,int l,int g,int h,U left){
    if(initial(&left))return 1;
    return grouped(k,l,g,h,left);
}
