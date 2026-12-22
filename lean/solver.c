/*
 * solver.c -- the CDCL solver ../src/sat2.c, changed to write proofs with hints for the checker in Star52/Sat.lean.
 * Usage: solver in.cnf|- proof|- [seed] [maxsec]      Exit 10 SAT, 20 UNSAT, 30 timeout.  Messages go to stderr.
 * Proof: a sequence of steps  slot n lit_1 .. lit_n m hint_1 .. hint_m , all numbers as base-128 varints.
 *   The clause (literals 2v or 2v+1, v = DIMACS variable - 1) follows by unit propagation along the hints, which are slots of
 *   stored clauses; it is then stored in the slot.  Slots 0, 1, .. hold the input clauses; slots of deleted clauses are reused.
 * This program need not be trusted.
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
typedef uint32_t u32; typedef uint64_t u64;
typedef struct { u32 c; u32 b; } W;                 /* c: cref, or BIN | slot; b: blocker */
#define BIN 0x80000000u                              /* a binary clause: BIN | slot */
typedef struct { W *d; int n, cap; } WL;
typedef struct { u32 *d; int n, cap; } V;
#define PUSH(v,x) do{ if((v).n==(v).cap){(v).cap=(v).cap?2*(v).cap:4;(v).d=realloc((v).d,sizeof(*(v).d)*(v).cap);} (v).d[(v).n++]=(x);}while(0)
#define L(x) ((x)>0?2u*(x):2u*(-(x))+1)
#define I(l) ((l)&1?-(int)((l)>>1):(int)((l)>>1))
#define H 4                                          /* header: size, lbd | learnt<<30 | dead<<31, used, slot */
static u32 *A; static u64 an, acap, waste;
#define SZ(c) A[c]
#define FL(c) A[(c)+1]
#define US(c) A[(c)+2]
#define ID(c) A[(c)+3]
#define LT(c) (A+(c)+H)
#define LBD(c) (FL(c)&0xFFFFFF)
static int nv; static WL *ws; static signed char *vl; static int *lev; static u32 *rs, *rb; static u32 *tr; static int tn, qh, *tl, nl;
/* reason: rs[v]=cref, BIN | slot (other literal in rb[v]) or 0 = none (cref 0 is reserved) */
static int *tp; static u32 *uid;                     /* position on the trail; slot of the unit clause (level 0) */
static double *act, inc = 1; static signed char *ph; static int *hp, hn, *hpos;
static V lr, orig; static FILE *pf; static char *pb; static u64 conf, decs, props; static u64 rng = 88172645463325252ULL;
static inline void hup(int i){int x=hp[i];while(i){int p=(i-1)>>1;if(act[x]<=act[hp[p]])break;hp[i]=hp[p];hpos[hp[i]]=i;i=p;}hp[i]=x;hpos[x]=i;}
static inline void hdn(int i){int x=hp[i];for(;;){int c=2*i+1;if(c>=hn)break;if(c+1<hn&&act[hp[c+1]]>act[hp[c]])c++;if(act[hp[c]]<=act[x])break;hp[i]=hp[c];hpos[hp[i]]=i;i=c;}hp[i]=x;hpos[x]=i;}
static inline void hins(int x){if(hpos[x]>=0)return;hp[hn]=x;hpos[x]=hn;hup(hn++);}
static int hpop(void){int x=hp[0];hn--;hpos[x]=-1;if(hn){hp[0]=hp[hn];hpos[hp[0]]=0;hdn(0);}return x;}
static inline void bump(int v){act[v]+=inc;if(act[v]>1e100){for(int i=1;i<=nv;i++)act[i]*=1e-100;inc*=1e-100;}if(hpos[v]>=0)hup(hpos[v]);}
/* ---- proof output ---- */
static V fr, hs, hv, hall; static u32 nslot; static char *hm; static u64 steps, nhint;
static u32 slot(void){ return fr.n?fr.d[--fr.n]:nslot++; }
static inline void num(u32 x){ if(!pf)return; while(x>127){putc_unlocked(x&127|128,pf);x>>=7;} putc_unlocked(x,pf); }
static void emit(const u32*l,int n,u32 id){ steps++;nhint+=hs.n; num(id);num(n);for(int i=0;i<n;i++)num(l[i]-2);num(hs.n);for(int i=0;i<hs.n;i++)num(hs.d[i]); }
static u32 newc(const u32*l,int n,int learnt,int lbd,u32 id){ if(an+n+H>acap){while(an+n+H>acap)acap=acap?acap+acap/2:1<<22;A=realloc(A,4*acap);} u32 c=an; A[c]=n;A[c+1]=lbd|(learnt?1u<<30:0);A[c+2]=2;A[c+3]=id;memcpy(A+c+H,l,4*n);an+=n+H; if(an>0x7F000000ull){fprintf(stderr,"arena overflow\n");exit(1);} return c;}
static void att(u32 c){u32*l=LT(c);W w={c,l[1]};PUSH(ws[l[0]^1],w);w.b=l[0];PUSH(ws[l[1]^1],w);}
static void attb(u32 a,u32 b,u32 id){W w={BIN|id,b};PUSH(ws[a^1],w);w.b=a;PUSH(ws[b^1],w);}
static inline void as(u32 l,u32 r,u32 b){int v=l>>1;vl[l]=1;vl[l^1]=-1;lev[v]=nl;rs[v]=r;rb[v]=b;tp[v]=tn;tr[tn++]=l;}
static u32 cfb[2];
/* returns 0 ok, else cref or BIN | slot (lits in cfb) */
static u32 prop(void){
  while(qh<tn){ u32 p=tr[qh++]; props++; WL*wl=&ws[p]; W*w=wl->d,*e=w+wl->n,*j=w; u32 np=p^1;
    while(w<e){ W x=*w++; signed char bv=vl[x.b]; if(bv>0){*j++=x;continue;}
      if(x.c>>31){*j++=x; if(bv<0){cfb[0]=np;cfb[1]=x.b;while(w<e)*j++=*w++;wl->n=j-wl->d;qh=tn;return x.c;} as(x.b,x.c,np);continue;}
      u32*l=A+x.c+H; if(FL(x.c)>>31)continue; u32 f=l[0]^l[1]^np; W y={x.c,f}; if(f!=x.b&&vl[f]>0){*j++=y;continue;}
      int n=SZ(x.c),k=2; while(k<n&&vl[l[k]]<0)k++;
      if(k<n){l[0]=f;l[1]=l[k];l[k]=np;PUSH(ws[l[1]^1],y);continue;}
      *j++=y; if(vl[f]<0){while(w<e)*j++=*w++;wl->n=j-wl->d;qh=tn;return x.c;}
      l[0]=f;l[1]=np;as(f,x.c,0);}
    wl->n=j-wl->d;}
  return 0;}
static void canc(int L0){ if(nl<=L0)return; for(int i=tn-1;i>=tl[L0];i--){u32 l=tr[i];int v=l>>1;ph[v]=!(l&1);vl[l]=vl[l^1]=0;rs[v]=0;hins(v);} tn=qh=tl[L0];nl=L0;}
/* hints: want(l) = the falsity of l is needed; close_() adds the reasons in the order of the trail */
static void want(u32 l){int v=l>>1;if(hm[v])return;hm[v]=1;PUSH(hall,v);if(!lev[v])PUSH(hs,uid[v]);else if(rs[v])PUSH(hv,v);}
static void wantc(u32 c,int skip){ if(c>>31){want(rb[skip]);return;} u32*l=LT(c);int n=SZ(c);for(int k=0;k<n;k++)if((int)(l[k]>>1)!=skip)want(l[k]); }
static void wantcf(u32 c){ if(c>>31){want(cfb[0]);want(cfb[1]);}else wantc(c,-1); }
static int cmpt(const void*a,const void*b){return tp[*(u32*)a]-tp[*(u32*)b];}
#define CID(c) ((c)>>31?(c)&~BIN:ID(c))
static void start_(void){hs.n=hv.n=hall.n=0;}
static void close_(u32 last){ for(int i=0;i<hv.n;i++)wantc(rs[hv.d[i]],hv.d[i]); qsort(hv.d,hv.n,4,cmpt); for(int i=0;i<hv.n;i++)PUSH(hs,CID(rs[hv.d[i]])); PUSH(hs,last); for(int i=0;i<hall.n;i++)hm[hall.d[i]]=0; }
static int e0=0;                                     /* level 0: every implied literal gets a unit clause */
static void units(void){ for(;e0<tn;e0++){u32 l=tr[e0];int v=l>>1;if(!rs[v])continue; start_();wantc(rs[v],v);close_(CID(rs[v]));uid[v]=slot();emit(&l,1,uid[v]);} }
static void fin(u32 cf){ start_();wantcf(cf);close_(CID(cf));emit(0,0,slot()); }
static u32 prop0(void){ u32 c=prop();units();if(c)fin(c);return c; }
static char *sn; static V lc, st, tc; static int *lm, stamp;
static int red(u32 lit,u32 abs_){ st.n=0;PUSH(st,lit);int top=tc.n; while(st.n){u32 q=st.d[--st.n];int v=q>>1;u32 one[1],*l;int n; if(rs[v]>>31){one[0]=rb[v];l=one;n=1;}else{l=LT(rs[v]);n=SZ(rs[v]);}
   for(int k=0;k<n;k++){int r=l[k]>>1; if(r==v||sn[r]||!lev[r])continue; if(rs[r]&&((1u<<(lev[r]&31))&abs_)){sn[r]=1;PUSH(st,l[k]);PUSH(tc,r);}else{for(int t=top;t<tc.n;t++)sn[tc.d[t]]=0;tc.n=top;return 0;}}} return 1;}
static int glue(const u32*l,int n){stamp++;int g=0;for(int i=0;i<n;i++){int x=lev[l[i]>>1];if(x&&lm[x]!=stamp){lm[x]=stamp;g++;}}return g;}
static u32 ana(u32 cf,int*bt,int*lbd){ u32 cf0=cf; lc.n=0;PUSH(lc,0);int pc=0,ix=tn-1;u32 p=0;tc.n=0;
  do{u32*l;int n;u32 one[1]; if(cf>>31){ if(p){one[0]=rb[p>>1];l=one;n=1;}else{l=cfb;n=2;} } else {l=LT(cf);n=SZ(cf); if(FL(cf)>>30&1){US(cf)=2; if(LBD(cf)>2){int g=glue(l,n);if(g&&g<LBD(cf))FL(cf)=(FL(cf)&0xFF000000)|g;}}}
    for(int k=0;k<n;k++){u32 q=l[k];int v=q>>1;if(q==p||sn[v]||!lev[v])continue;sn[v]=1;PUSH(tc,v);bump(v);if(lev[v]>=nl)pc++;else PUSH(lc,q);}
    while(!sn[tr[ix]>>1])ix--; p=tr[ix--]; cf=rs[p>>1]; sn[p>>1]=0; pc--;}while(pc);
  lc.d[0]=p^1; u32 ab=0; for(int i=1;i<lc.n;i++)ab|=1u<<(lev[lc.d[i]>>1]&31); int j=1; for(int i=1;i<lc.n;i++){u32 q=lc.d[i];if(!rs[q>>1]||!red(q,ab))lc.d[j++]=q;} lc.n=j;
  for(int i=0;i<tc.n;i++)sn[tc.d[i]]=0;
  *bt=0; if(lc.n>1){int m=1;for(int i=2;i<lc.n;i++)if(lev[lc.d[i]>>1]>lev[lc.d[m]>>1])m=i;u32 t=lc.d[1];lc.d[1]=lc.d[m];lc.d[m]=t;*bt=lev[lc.d[1]>>1];} *lbd=glue(lc.d,lc.n);
  start_();for(int i=0;i<lc.n;i++){hm[lc.d[i]>>1]=1;PUSH(hall,lc.d[i]>>1);} wantcf(cf0);close_(CID(cf0));u32 id=slot();emit(lc.d,lc.n,id);return id;}
static int locked(u32 c){u32 l=LT(c)[0];return (vl[l]>0&&rs[l>>1]==c)||(vl[LT(c)[1]]>0&&rs[LT(c)[1]>>1]==c);}
static void kill_(u32 c){PUSH(fr,ID(c));FL(c)|=1u<<31;waste+=SZ(c)+H;}
static void gc(void){ u32*B=malloc(4*acap);u64 bn=1; V*vs[2]={&orig,&lr}; for(int t=0;t<2;t++){int j=0;for(int i=0;i<vs[t]->n;i++){u32 c=vs[t]->d[i];if(FL(c)>>31)continue;u32 n=SZ(c)+H;memcpy(B+bn,A+c,4*n);if(locked(c)){u32 l0=LT(c)[0];u32 l=vl[l0]>0&&rs[l0>>1]==c?l0:LT(c)[1];rs[l>>1]=bn;}vs[t]->d[j++]=bn;bn+=n;}vs[t]->n=j;}
  free(A);A=B;an=bn;waste=0; for(int i=2;i<2*nv+2;i++){int j=0;for(int k=0;k<ws[i].n;k++)if(ws[i].d[k].c>>31)ws[i].d[j++]=ws[i].d[k];ws[i].n=j;} for(int t=0;t<2;t++)for(int i=0;i<vs[t]->n;i++)att(vs[t]->d[i]);}
static int cmpc(const void*a,const void*b){u32 x=*(u32*)a,y=*(u32*)b;int p=LBD(x),q=LBD(y);if(p!=q)return q-p;return (int)SZ(y)-(int)SZ(x);}
/* top-level simplification: drop satisfied clauses */
static int lastfix=0;
static void simp(void){ if(tn==lastfix)return; V*vs[2]={&orig,&lr}; for(int t=0;t<2;t++)for(int i=0;i<vs[t]->n;i++){u32 c=vs[t]->d[i];if(FL(c)>>31)continue;u32*l=LT(c);for(u32 k=0;k<SZ(c);k++)if(vl[l[k]]>0&&!lev[l[k]>>1]){kill_(c);break;}} for(int i=0;i<tn;i++)rs[tr[i]>>1]=0; lastfix=tn;}
static void reduce(void){ static V t;t.n=0; int j=0; for(int i=0;i<lr.n;i++){u32 c=lr.d[i];if(FL(c)>>31)continue;lr.d[j++]=c;u32 g=LBD(c);if(g<=2)continue;if(US(c)){US(c)--; if(g<=6)continue; if(US(c)==1)continue;} if(locked(c))continue;PUSH(t,c);} lr.n=j;
  qsort(t.d,t.n,4,cmpc); for(int i=0;i<t.n/2;i++)kill_(t.d[i]); j=0;for(int i=0;i<lr.n;i++)if(!(FL(lr.d[i])>>31))lr.d[j++]=lr.d[i];lr.n=j;}
/* add derived clause (at level 0 context or as learnt with literals ordered) */
static int unsat=0;
static u32 addl(u32*l,int n,int g,u32 id){ if(n==1){ if(vl[l[0]]<0){start_();want(l[0]);close_(id);emit(0,0,slot());unsat=1;} else if(!vl[l[0]]){as(l[0],0,0);uid[l[0]>>1]=id;if(prop0())unsat=1;} return 0;} if(n==2){attb(l[0],l[1],id);return 0;} u32 c=newc(l,n,1,g,id);PUSH(lr,c);att(c);return c;}
static u64 vprops=0, sprops=0;
static void vivify(void){ /* level 0 required */
  static V t; t.n=0; for(int i=0;i<lr.n;i++){u32 c=lr.d[i];if(!(FL(c)>>31)&&LBD(c)<=6&&!(FL(c)>>29&1))PUSH(t,c);} qsort(t.d,t.n,4,cmpc); static V o,k; u64 p0=props;
  for(int i=t.n-1;i>=0&&!unsat;i--){ u32 c=t.d[i]; if(FL(c)>>31)continue; if((double)(props-p0)+vprops>0.15*(double)(sprops+1e6)) break; FL(c)|=1u<<29; o.n=0;int n=SZ(c);int sat=0; for(int q=0;q<n;q++){u32 l=LT(c)[q];if(vl[l]>0)sat=1;PUSH(o,l);} if(sat)continue;
    for(int a=1;a<n;a++){u32 x=o.d[a];int b=a;while(b&&act[o.d[b-1]>>1]<act[x>>1]){o.d[b]=o.d[b-1];b--;}o.d[b]=x;}
    FL(c)|=1u<<31; /* ignore c during its own vivification: watches must survive */
    /* temporarily dead clauses lose watches when visited; so re-add clause afterwards as new */
    k.n=0;int done=0;u32 cf=0; for(int a=0;a<n&&!done;a++){u32 l=o.d[a]; if(vl[l]<0)continue; if(vl[l]>0){PUSH(k,l);done=1;break;} PUSH(k,l); tl[nl++]=tn; as(l^1,0,0); if((cf=prop()))done=2;}
    int m=k.n; u32*src=k.d,id=ID(c); 
    if(m<n){start_(); if(done==2){wantcf(cf);close_(CID(cf));}else if(done==1){int v=k.d[m-1]>>1;wantc(rs[v],v);close_(CID(rs[v]));}else{wantc(c,-1);close_(id);} id=slot();emit(src,m,id);} else src=o.d;
    canc(0); if(m==0){unsat=1;break;} int g=LBD(c); if(g>m-1)g=m>2?m-1:1; if(g<1)g=1; u32 tmp[4096]; if(m>4096){exit(1);} memcpy(tmp,src,4*m);
    waste+=SZ(c)+H; if(m<n)PUSH(fr,ID(c)); u32 cc=addl(tmp,m,g,id); if(cc){US(cc)=2;FL(cc)|=1u<<29;} }
  vprops+=props-p0; sprops-=0;}
int main(int ac,char**av){ if(ac<3)return 2; FILE*f=strcmp(av[1],"-")?fopen(av[1],"r"):stdin;if(!f){perror("cnf");return 1;}
  pf=strcmp(av[2],"-")?fopen(av[2],"w"):stdout;if(!pf){perror("proof");return 1;} pb=malloc(1<<22);setvbuf(pf,pb,_IOFBF,1<<22);
  if(ac>3)rng^=atoll(av[3])*0x9E3779B97F4A7C15ULL; double maxs=ac>4?atof(av[4]):1e18;
  char ln[1<<12];int nc=0;while(fgets(ln,sizeof ln,f))if(ln[0]=='p'){sscanf(ln,"p cnf %d %d",&nv,&nc);break;}
  ws=calloc(2*nv+2,sizeof(WL));vl=calloc(2*nv+2,1);lev=calloc(nv+1,4);rs=calloc(nv+1,4);rb=calloc(nv+1,4);tr=malloc(4*(nv+1));tl=malloc(4*(nv+2));act=calloc(nv+1,8);ph=calloc(nv+1,1);hp=malloc(4*(nv+1));hpos=malloc(4*(nv+1));sn=calloc(nv+1,1);lm=calloc(nv+2,4);tp=calloc(nv+1,4);uid=calloc(nv+1,4);hm=calloc(nv+1,1);
  acap=1<<22;A=malloc(4*acap);an=1; for(int v=0;v<=nv;v++)hpos[v]=-1; for(int v=1;v<=nv;v++){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;act[v]=(double)(rng>>40)*1e-9;} char*occ=calloc(nv+1,1);
  V b={0},un={0},ui={0};int x;u32 ix=0;while(fscanf(f,"%d",&x)==1){ if(x){occ[abs(x)]=1;PUSH(b,L(x));continue;} int k=0,ta=0;for(int i=0;i<b.n;i++){int d=0;for(int j=0;j<k;j++){d|=b.d[j]==b.d[i];ta|=b.d[j]==(b.d[i]^1);}if(!d)b.d[k++]=b.d[i];} b.n=0;u32 id=ix++;if(ta)continue; if(!k){start_();close_(id);emit(0,0,nc);unsat=1;break;}else if(k==1){PUSH(un,b.d[0]);PUSH(ui,id);}else if(k==2)attb(b.d[0],b.d[1],id);else{u32 c=newc(b.d,k,0,0,id);PUSH(orig,c);att(c);}}
  nslot=nc;
  for(int v=1;v<=nv;v++)if(occ[v])hins(v);
  for(int i=0;i<un.n&&!unsat;i++){u32 l=un.d[i];if(vl[l]<0){start_();want(l);close_(ui.d[i]);emit(0,0,slot());unsat=1;}else if(!vl[l]){as(l,0,0);uid[l>>1]=ui.d[i];}} if(!unsat&&prop0())unsat=1;
  struct timespec t0,t1;clock_gettime(CLOCK_MONOTONIC,&t0);
  double ef=0,es=0;u64 lastr=0,nred=2000,redi=2000;u64 redc=0; double bf=0,bs=0,wf=1,wsl=1;
  while(!unsat){ u32 cf=nl?prop():prop0();
    if(cf){conf++; if(!nl){unsat=1;break;} int bt,g;u32 id=ana(cf,&bt,&g);canc(bt);
      if(lc.n==1){as(lc.d[0],0,0);uid[lc.d[0]>>1]=id;}else if(lc.n==2){attb(lc.d[0],lc.d[1],id);as(lc.d[0],BIN|id,lc.d[1]);}else{u32 c=newc(lc.d,lc.n,1,g,id);PUSH(lr,c);att(c);as(lc.d[0],c,0);}
      inc/=0.95; wf*=1-1./32;wsl*=1-1./16384; ef+=(g-ef)/32;es+=(g-es)/16384; bf=ef/(1-wf);bs=es/(1-wsl);
      if(!(conf&0x3FF)){clock_gettime(CLOCK_MONOTONIC,&t1);double dt=(t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec); if(!(conf&0xFFFFF))fprintf(stderr,"c [%.0fs] conf=%lu dec=%lu learnts=%d fixed=%d lbd=%.1f arena=%luM\n",dt,conf,decs,lr.n,nl?tl[0]:tn,bs,an>>18); if(dt>maxs){fprintf(stderr,"s UNKNOWN\n");fprintf(stderr,"c conflicts=%lu time=%.2fs\n",conf,dt);return 30;}}
    } else {
      if(conf>=lastr+2&&bf>1.10*bs){lastr=conf;canc(0);
        if(conf>=nred){redc++;redi+=300;nred=conf+redi;simp();reduce();sprops=props-vprops; if(redc%4==0)vivify(); if(unsat)break; if(waste*4>an)gc(); continue;}}
      else if(conf>=nred+20000){canc(0);nred=conf;lastr=0;bf=1e9;continue;}
      int v=0;while(hn){int c=hpop();if(!vl[2*c]){v=c;break;}} if(!v){fprintf(stderr,"s SATISFIABLE conflicts=%lu\n",conf);return 10;}
      decs++;tl[nl++]=tn;as(2*v+(ph[v]?0:1),0,0);}}
  fclose(pf); clock_gettime(CLOCK_MONOTONIC,&t1);fprintf(stderr,"s UNSATISFIABLE conflicts=%lu steps=%lu hints=%lu time=%.2f\n",conf,steps,nhint,(t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec));return 20;}
