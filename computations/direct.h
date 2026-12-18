/* Coefficients of 3^b M/S^2 = aL+bG+cH+dH^2+e.
   L=(n-P(x))/S^3, H=x/S, G=(1/S^2-1)/3 */
static void term(int b,int j,int d,const Form *f){
    int q=p3[b],v=1<<d;
    int prec=depth(d);
    I dif=(I)j-2LL*f->E*q;
    if(((I)j*A2-2LL*f->E*q)%4)exit(60);
    I two=((I)j*A2-2LL*f->E*q)/4;
    int row=f->row[(1<<prec)+mod(two*mi2[b],1<<prec)];
    if(row<0||row>=NR)exit(59);
    if(!row)return;
    if(cnt[b]>=MAXA)exit(22);
    Act *o=terms[b]+cnt[b]++;
    int m=mp,u=u4,vv=vi3[d];
    o->a=mod((I)u*v,m);
    o->b=mod((I)u*dif,m);
    o->c=mod(-2LL*u*mod(((I)j*j%m)*vv,m),m);
    o->d=mod(2LL*u*j,m);
    int m3=3*m;
    I h3=((I)j*j%m3)*j%m3;
    I g3=((I)q*q%m3)*q%m3;
    I w=vi3s[d];
    int ei=mod(dif+2LL*w*mod(h3-2LL*f->D*g3,m3),m3);
    if(ei%3)exit(23);
    o->e=mod((I)u*(ei/3),m);
    o->base=q;o->row=row;
    int t=j%5,s=q%5,iv=vi5[d];
    int a;
    int qi=qi5[b];
    a=mod(4LL*v*qi,5);
    int z=mod(4*dif*qi,5);
    int c=mod(-3LL*t*t*iv*qi,5);
    int dd=mod(3LL*t*qi,5);
    int e=mod(3LL*qi*(dif+2LL*iv*iv*(t*t*t-2LL*f->D*s*s*s)),5);
    o->m5=a+5*(z+5*(c+5*(dd+5*e)));
}
/* Lift the three roots of a cubic modulo 3^(b+1). */
static void create(int b,int L,int G,int H){
    int roots[3]={0,1,2},q=p3[b],period=3*q;
    for(int s=0;s<3;s++){
        int y=s;
        for(int k=1;k<=b;k++){
            int m=p3[k+1];
            I h2=(I)H*H%m;
            int u=mod(3LL*L+y*(1LL+3LL*G+6LL*h2)-6LL*H*(((I)y*y)%m)+2LL*y*(((I)y*y)%m),m);
            if(u%p3[k])exit(24);
            y+=((3-u/p3[k])%3)*p3[k];
        }
        roots[s]=y;
    }
    cnt[b]=0;
    int jump=4*period;
    for(int i=0;i<wc[b];i++){
        Win win=ws[b][i];
        const Form *f=form+win.i;
        if(b==0){
            for(int j=win.lo;j<=win.hi;j+=4)term(b,j,win.d,f);
            continue;
        }
        for(int z=0;z<3;z++){
            int r=mod((I)roots[z]*(1<<win.d)+2LL*f->E*q,period);
            /* choose j = r + period*h congruent to win.lo modulo four */
            r+=period*mod((I)period*(win.lo-r),4);
            int j=win.lo+mod((I)r-win.lo,jump);
            for(;j<=win.hi;j+=jump)term(b,j,win.d,f);
        }
    }
    built[b]+=cnt[b];
}

static int miss_num;
static int solve(int k,int L,int G,int H,U alive){
    int m=p3[k];
    nodes[k]++;
    if(++work>cap)return 0;
    /* First re-test old candidates with one more trit. */
    int lo=higher(0,k-K),hi=lower(B,k);
    int h2=mod((I)H*H,m);
    for(int b=lo;b<=hi;b++){
        if(b==k){
            if(wc[b]<0)window(b);
            create(b,L,G,H);
        }
        int s=p3[k-b];
        for(int i=0;i<cnt[b];i++){
            const Act *o=terms[b]+i;
            int r=mod((I)o->a*L+(I)o->b*G+(I)o->c*H+(I)o->d*h2+o->e,m);
            if(r%o->base)exit(26);
            int ix=good[o->row][s+r/o->base];
            if(ix==31)return 1;
            if(ix){
                alive&=~mask5[o->m5][ix];
                if(!alive)return 1;
            }
        }
    }
    growth[k]++;
    if(k==B+K){
        miss_num=1;
        return 0;
    }
    for(int ii=0;ii<27;ii++)
        if(!solve(k+1,L+m*(ii%3),G+m*(ii/3%3),H+m*(ii/9),alive))return 0;
    return 1;
}
