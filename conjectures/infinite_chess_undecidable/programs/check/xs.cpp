// xs : exact search for the walls of a piece (rooms, caps, crossings, corridors: every file that sag reads).
//   apt-get install libcadical-dev ; g++ -std=c++17 -O3 -march=native -o xs xs.cpp -lcadical
//   ./xs file secs seed out     last line: YES (out has the walls) | NO (no walls exist, see below) | TIME (out has the best so far)
// How: a SAT solver proposes all walls at once ; the game of sag is played with them ; every leak gets a finite refutation, and its
// checks become clauses "Black is safe here and White can check so -> one of ALL answers that any walls could give, and Black is safe there".
// So nothing is learnt twice, and a contradiction means that no walls exist, for wall squares at most 3 away from the open ones, wall
// pieces . p n b r q P N (NON=1: no N), and answers from at most JM (6) empty wall squares away. "also", "in check" and the tame rule are fixed clauses.
// env: QUICK=1 fewer wrong states (caps) ; K0=0 the king's own squares on a row count for the tame rule ; LOG=1 progress ; CHK=1 tests the
// walls in the file against the fixed clauses ; RB budget of a refutation ; MR refutations a round. Check the result with sag, saf, exp.
// SLIM=secs : after YES fill the holes in the walls and take white pieces out of them, as many as possible (TRY=secs for one trial)
// CUT=secs : then forbid, one by one, the white checks with the most positions behind them, as long as Black's set of positions gets smaller
//   (a room: 19,500 positions -> 1,000 in 20 s). To shorten finished walls give the file itself as input. A NO? instead of NO rests on a guess.
#include <bits/stdc++.h>
using namespace std;
// own pool: most of the time went into malloc
static char*plP=nullptr;static size_t plL=0;struct FL{FL*n;};static FL*fls[131];
void*operator new(size_t n){size_t c=(n+31)>>4;if(c>128){size_t*p=(size_t*)malloc(n+16);if(!p)abort();p[1]=0;return p+2;}if(FL*f=fls[c]){fls[c]=f->n;return f;}n=c<<4;if(plL<n){plL=1<<22;plP=(char*)malloc(plL);if(!plP)abort();}size_t*p=(size_t*)plP;plP+=n;plL-=n;p[1]=c;return p+2;}
void operator delete(void*q)noexcept{if(!q)return;size_t*p=(size_t*)q;size_t c=p[-1];if(!c){free(p-2);return;}((FL*)q)->n=fls[c];fls[c]=(FL*)q;}
void operator delete(void*q,size_t)noexcept{operator delete(q);}
typedef unsigned char u8;typedef pair<int,int> Pt;
static const int N=96,H0=48,NN=N*N;static u8 B0[NN];static int rst[NN];static int cst=1;static int rl[NN];static int nrl=0;struct Bd{u8 a[NN];inline u8 rd(int i){if((unsigned)i>=(unsigned)NN)return 14;if(rst[i]!=cst){rst[i]=cst;rl[nrl++]=i;}return a[i];}struct Ref{Bd&b;int i;inline operator u8()const{return b.rd(i);}inline void operator=(u8 v){b.a[i]=v;}};inline Ref operator[](int i){return Ref{*this,i};}};static Bd B;
static const int DIRS[8]={1,-1,N,-N,N+1,-N-1,N-1,-N+1};static const int HOPS[8]={2*N+1,-2*N-1,2*N-1,-2*N+1,N+2,-N-2,N-2,-N+2};static const int LOW[2]={-N-1,-N+1},HIGH[2]={N+1,N-1};
static inline bool inner(int m,int i){int x=i%N,y=i/N;return i>=0&&i<NN&&x>=m&&x+m<N&&y>=m&&y+m<N;}
static inline int id(Pt p){return (p.second+H0)*N+p.first+H0;}static inline Pt un(int i){return {i%N-H0,i/N-H0};}
static vector<pair<int,int>> L;static int lineOf(int j,int D){for(size_t i=0;i<L.size();i++)if(L[i].first==j&&L[i].second==D)return i+2;return 0;}
struct Pos{int k,a,b;u8 t;};static Pos P;// t: 0 genuine 1 tainted ; +2 = entered without the guard
static inline int walk(int D,int i){do i+=D;while(!B[i]);return i;}
static bool seen(int D,int i){int e=walk(D,i);if(B[e]==13)return true;if(B[e]!=8)return false;int l=lineOf(e,D);return l&&(l==P.a||l==P.b);}
static bool att(){int k=P.k;for(int D:DIRS)if(seen(D,k))return true;for(int D:HOPS)if(B[k+D]==10)return true;for(int D:LOW)if(B[k+D]==9)return true;return false;}
struct M{int q,f,t,c;};// q 0 piece f->t code c ; q 1/2 queen a/b: t>=0 lands on t, else slot -t
static bool comes(int t,int a){if(a<=1)return false;if(a<1000){auto&l=L[a-2];int x=t%N,y=t/N,lx=l.first%N,ly=l.first/N;if((l.second==1||l.second==-1)?y!=ly:x!=lx)return false;return walk(l.second,t)==l.first;}int q=a-1000,dx=q%N-t%N,dy=q/N-t/N;if((!dx&&!dy)||(dx&&dy&&abs(dx)!=abs(dy)))return false;int D=(dx>0)-(dx<0)+N*((dy>0)-(dy<0));return walk(D,t)==q;}
static bool moves(vector<M>&o){int k=P.k;if(!inner(6,k))return false;for(int D:HOPS)if(B[k+D]<8)for(int E:HOPS)if(B[k+D+E]==10)o.push_back({0,k+D+E,k+D,10});
 for(int D:LOW){int t=k+D;if(!B[t]){if(B[t-N]==9)o.push_back({0,t-N,t,9});}else if(B[t]<8)for(int E:LOW)if(B[t+E]==9)o.push_back({0,t+E,t,9});}
 auto land=[&](int t){if(P.a&&comes(t,P.a))o.push_back({1,0,t,13});if(P.b&&comes(t,P.b))o.push_back({2,0,t,13});};
 for(int D:DIRS){int i=k;while(true){int t=i+D;u8 c=B[t];if(!c){land(t);i=t;continue;}if(c<8)land(t);else if(c==8){int l=lineOf(t,D);if(l){if(P.a&&P.a!=l)o.push_back({1,0,-l,0});if(P.b&&P.b!=l)o.push_back({2,0,-l,0});}}else if(c==13);else if(seen(D,t)){if(c==10){for(int E:HOPS)if(B[t+E]<8)o.push_back({0,t,t+E,10});}else{if(!B[t+N])o.push_back({0,t,t+N,9});for(int E:HIGH)if(B[t+E]&&B[t+E]<8)o.push_back({0,t,t+E,9});}}break;}}return true;}
static int stepPre=0,stepPost=0;// slots of the planned queen step
static unsigned long Zb[16][NN];static unsigned long HH=0;struct Und{Pos p;unsigned long h=HH;int i[3];u8 c[3];int n=0;void set(int j,u8 v){i[n]=j;c[n]=B.rd(j);HH^=Zb[c[n]][j]^Zb[v][j];n++;B.a[j]=v;}void undo(){while(n){n--;B.a[i[n]]=c[n];}P=p;HH=h;}};
static Und doM(const M&m){Und u;u.p=P;if(!m.q){u.set(m.f,0);u.set(m.t,m.c);}else{int&s=m.q==1?P.a:P.b;int o=s;if(s>=1000)u.set(s-1000,0);if(m.t>=0){u.set(m.t,13);s=1000+m.t;}else s=-m.t;if(!(o==stepPre&&s==stepPost))P.t|=1;}return u;}
static Und doB(int f,int t){Und u;u.p=P;u8 c=B[f];u.set(f,0);u.set(t,c);if(c==6)P.k=t;if(P.a==1000+t)P.a=0;if(P.b==1000+t)P.b=0;return u;}
static void answers(vector<Pt>&o){int k=P.k;int ch=-1,nc=0;for(int D:HOPS)if(B[k+D]==10){ch=k+D;nc++;}for(int D:LOW)if(B[k+D]==9){ch=k+D;nc++;}vector<int> ray;for(int D:DIRS)if(seen(D,k)){nc++;int i=k;while(true){i+=D;if(B[i]){if(B[i]==13)ray.push_back(i);break;}ray.push_back(i);}}
 if(nc==1){if(ch>=0)ray.push_back(ch);for(int t:ray){bool cap=B[t]!=0;for(int z=0;z<8;z++){int e=walk(DIRS[z],t);u8 c=B[e];if(c==5||(z<4&&c==4)||(z>=4&&c==3))o.push_back({e,t});}for(int D:HOPS)if(B[t+D]==2)o.push_back({t+D,t});if(cap){for(int D:HIGH)if(B[t+D]==1)o.push_back({t+D,t});}else if(B[t+N]==1)o.push_back({t+N,t});}}
 for(int D:DIRS){int t=k+D;if(B[t]==0||B[t]>=9)o.push_back({k,t});}}
typedef string Key;static vector<int> diffs(){return {};}
static vector<int> touched;// squares that differ from base are searched among touched ones
static vector<char> isT(NN,0);
static vector<char> endKind(NN,0);// 1 exit , 2 entrance end
static inline unsigned long mix(unsigned long x){x^=x>>31;x*=0x9E3779B97F4A7C15UL;x^=x>>29;x*=0xBF58476D1CE4E5B9UL;x^=x>>32;return x;}
typedef vector<pair<int,u8>> DL;
static unsigned long keyOf(const DL&d,const Pos&p){unsigned long h=mix(((unsigned long)p.k<<40)^((unsigned long)p.a<<24)^((unsigned long)p.b<<8)^p.t^0x1234567UL);for(auto&x:d)h^=mix(((unsigned long)x.first<<8)+x.second+77);return h;}
static int LO=0;// guarded line of the cap
static vector<int> lineSq0;
static string mk(const vector<pair<int,u8>>&d,const Pos&p){string s;s.reserve(d.size()*3+10);auto ad=[&](int v){s.push_back(v&255);s.push_back(v>>8);};for(auto&x:d){ad(x.first);s.push_back(x.second);}ad(p.k);ad(p.a);ad(p.b);s.push_back(p.t);return s;}
static set<int> postSet;// slots on the room's column
static bool room=false;static pair<int,int> outRight;
static int SG=getenv("SG")?atoi(getenv("SG")):1;static int STRICT=getenv("STRICT")?atoi(getenv("STRICT")):2;static int endVal(const vector<pair<int,u8>>&d){ // 1 accept 0 lose
 bool wh=false;for(auto&x:d)wh=true;int a=P.a,b=P.b;if(a>=1000||b>=1000)return 0;if(P.t&2)return 0;if(LO&&(a==1||b==1))return 0;/* the mover did not move: she would stand in the way in the next room */if(!a||!b)return STRICT==2?0:!(wh&&STRICT);
 if(LO&&!SG){if(a!=LO&&b!=LO)return 1;}
 if(!(P.t&1)&&!wh&&((a==outRight.first&&b==outRight.second)||(b==outRight.first&&a==outRight.second)))return 1;return 0;}
static int cntChecks(){vector<M> o;if(!moves(o))return 1000;return o.size();}
static void applyD(const vector<pair<int,u8>>&d,const Pos&p){HH=0;for(auto&x:d){HH^=Zb[B0[x.first]][x.first]^Zb[x.second][x.first];B.a[x.first]=x.second;}P=p;B.a[P.k]=6;}
static vector<pair<int,u8>> curd(const vector<pair<int,u8>>&d,const Und&u,const Und&v){vector<pair<int,u8>> r;r.reserve(d.size()+4);auto ad=[&](int q){for(auto&x:r)if(x.first==q)return;u8 c=B.a[q];if(c==6)c=0;if(c!=B0[q])r.push_back({q,c});};for(auto&x:d)ad(x.first);for(int i=0;i<u.n;i++)ad(u.i[i]);for(int i=0;i<v.n;i++)ad(v.i[i]);sort(r.begin(),r.end());return r;}
static int LA=getenv("LA")?atoi(getenv("LA")):1;
static bool fin(int d);
static bool finA(int d){vector<Pt> o;answers(o);for(auto&a:o){Und v=doB(a.first,a.second);bool ok=!att()&&!endKind[P.k]&&fin(d);v.undo();if(ok)return true;}return false;}
static bool fin(int d){vector<M> mv;if(!moves(mv))return false;if(mv.empty())return true;if(d<=0||mv.size()>(size_t)8*d)return false;for(auto&m:mv){Und u=doM(m);bool ok=finA(d-1);u.undo();if(!ok)return false;}return true;}
struct Q{char t;int i;};struct St{Pt k;int ty;Pt f,t;Q q;};struct Strand{vector<St> s;Pt e;Q X{'g',0},Y{'g',0};bool ctx=false;};static vector<Strand> G;
struct Root{DL d;Pos p;int ty;/*0 knight 1/2 queen 3 none*/int f,t,slot;int nx;string name;int nd;};static vector<Root> R;static unordered_set<unsigned long> RK;static int NLIM=getenv("NLIM")?atoi(getenv("NLIM")):150;static bool VV=false;
static string mvs(const M&m){char b[80];Pt a=un(m.f),c=un(m.t>=0?m.t:0);if(m.q)if(m.t>=0)sprintf(b,"Q%d>(%d,%d)",m.q,c.first,c.second);else sprintf(b,"Q%d>line%d",m.q,-m.t);else sprintf(b,"(%d,%d)-(%d,%d)%c",a.first,a.second,c.first,c.second,m.c==10?'N':'P');return b;}

// ---- persistent game graph: a node keeps its checks and answers until a wall square it has read changes
static const int NW=20;struct Bits{unsigned long w[NW];void clear(){memset(w,0,sizeof w);}bool has(int i)const{return i>=0&&(w[i>>6]>>(i&63)&1);}void add(int i){w[i>>6]|=1UL<<(i&63);}};
static vector<int> nix(NN,-1);static vector<int> chg;// near index ; changed near indices of this trial
static bool hit(const Bits&b){for(int i:chg)if(b.has(i))return true;return false;}
struct An{int f,t,s,c;};static const int ACC=-1;struct Mv{M m;vector<An> a;bool full=false,hint=false;shared_ptr<Bits> fail;};struct Ex{bool valid=false,ok=true;vector<Mv> mv;Bits b;Ex(){b.clear();}};
struct Nd{DL d;Pos p;int cc=0;/* number of checks when first seen: only a guess for the order, its reads are not kept */int root=-1;Ex mn,tr;long trid=-1;long ep=-1,pe=-1;int pn,dn;int lm=-1;/* the check that was found to win first: the reason must not go round in circles */bool path=false;int st=0;/*1 queued 2 expanded 3 lost*/vector<pair<int,int>> deps;};
static deque<Nd> V;static unordered_map<unsigned long,int> ix;static long trial=0,ep=0;static vector<int> Qu,vis;static int leaks=0;static size_t qh=0;
static int node(const DL&d,const Pos&p){unsigned long k=keyOf(d,p);auto it=ix.find(k);if(it!=ix.end())return it->second;int i=V.size();ix[k]=i;V.emplace_back();V[i].d=d;V[i].p=p;return i;}
static void addReads(Bits&b){for(int i=0;i<nrl;i++){int j=nix[rl[i]];if(j>=0)b.add(j);}}
static inline bool canGo(int f,int t){u8 c=B[f],e=B[t];if(!c||c>6)return false;if(e&&e<9)return false;int df=f-t;if(c==1)return e?(df==N+1||df==N-1):df==N;if(c==2){for(int D:HOPS)if(D==df)return true;return false;}if(c==6){for(int D:DIRS)if(D==df)return true;return false;}int dx=f%N-t%N,dy=f/N-t/N;bool ort=!dx||!dy;if(!ort&&abs(dx)!=abs(dy))return false;if(c==4&&!ort)return false;if(c==3&&ort)return false;int D=(dx>0)-(dx<0)+N*((dy>0)-(dy<0));return walk(D,t)==f;}
// position after an answer (board holds it): node id, ACC, or -2 = not allowed
static int succ(const DL&d,const Und&u,const Und&v,DL&nd){if(att())return -2;nd=curd(d,u,v);if(P.a==0||P.b==0)P.t&=2;if(P.a>P.b)swap(P.a,P.b);if(endKind[P.k]==1)return endVal(nd)?ACC:-2;if(endKind[P.k])return -2;unsigned long k=keyOf(nd,P);if(RK.count(k))return ACC;return node(nd,P);}
static void fullList(const DL&d,const Und&u,Mv&m){m.full=true;m.hint=false;m.fail.reset();m.a.clear();vector<Pt> os;answers(os);for(auto&a:os){Und v=doB(a.first,a.second);DL nd;int s=succ(d,u,v,nd);if(s>-2){int c=0;if(s!=ACC){if(!inner(6,P.k))c=1000;else{int&cc=V[s].cc;if(!cc){int n0=nrl;cc=max(1,cntChecks());while(nrl>n0)rst[rl[--nrl]]=0;}c=cc;}}if(s==ACC)m.a.insert(m.a.begin(),An{a.first,a.second,s,c});else if(c<1000)m.a.push_back(An{a.first,a.second,s,c});}v.undo();if(s==ACC)break;}}
static void compute(int n,Ex&o){DL d=V[n].d;Pos p=V[n].p;vector<Mv>&old=V[n].trid==trial?V[n].tr.mv:V[n].mn.mv;o=Ex();o.valid=true;cst++;nrl=0;applyD(d,p);vector<M> mv;o.ok=moves(mv);if(o.ok)for(auto&m:mv){Mv z;z.m=m;for(auto&w:old)if(w.m.q==m.q&&w.m.f==m.f&&w.m.t==m.t&&w.m.c==m.c){if(w.hint&&w.a.size()){An a=w.a[0];Und u=doM(m);if(canGo(a.f,a.t)){Und v=doB(a.f,a.t);DL nd;int s=succ(d,u,v,nd);v.undo();if(s>-2){z.a.push_back({a.f,a.t,s,a.c});z.hint=true;}}u.undo();}break;}o.mv.push_back(move(z));}
 for(auto&x:d)B.a[x.first]=B0[x.first];B.a[p.k]=B0[p.k];HH=0;addReads(o.b);}
static Ex*cur(int n){Nd&x=V[n];if(x.trid==trial)return &x.tr;if(x.mn.valid&&!hit(x.mn.b))return &x.mn;Ex e;compute(n,e);Nd&y=V[n];if(!y.mn.valid&&!hit(e.b)){y.mn=move(e);return &y.mn;}y.tr=move(e);y.trid=trial;return &y.tr;}
static Ex*own(int n,const Bits&b){Ex*e=cur(n);Nd&y=V[n];if(e==&y.mn&&hit(b)){y.tr=y.mn;y.trid=trial;e=&y.tr;}return e;}
static void ensureFull(int n){Ex*e=cur(n);bool need=false;for(auto&m:e->mv)if(!m.full)need=true;if(!need)return;DL&d=V[n].d;Pos p=V[n].p;vector<Mv> z=e->mv;cst++;nrl=0;applyD(d,p);for(auto&m:z)if(!m.full){An h;bool hh=m.hint&&m.a.size();if(hh)h=m.a[0];Und u=doM(m.m);fullList(d,u,m);u.undo();if(hh)for(size_t j=0;j<m.a.size();j++)if(m.a[j].f==h.f&&m.a[j].t==h.t){rotate(m.a.begin(),m.a.begin()+j,m.a.begin()+j+1);m.hint=true;break;}}for(auto&x:d)B.a[x.first]=B0[x.first];B.a[p.k]=B0[p.k];HH=0;Bits b;b.clear();addReads(b);e=own(n,b);e->mv=move(z);for(int k=0;k<NW;k++)e->b.w[k]|=b.w[k];}
static inline void touch(int n){Nd&x=V[n];if(x.ep!=ep){x.ep=ep;x.st=0;x.deps.clear();}}
// ---- proof numbers: Black proves that he is safe
static const int INF=1000000;static int budget=0,stall=0;static long nexp=0;/* new positions looked at */static vector<int> seenN;static long pe=0;
static inline void val(const An&a,int&p,int&d){if(a.s==ACC||!a.c){p=0;d=INF;return;}Nd&x=V[a.s];if(x.ep==ep){if(x.st==3){p=INF;d=0;return;}if(x.st){p=0;d=INF;return;}}if(x.path){p=0;d=INF;return;}if(x.pe==pe){p=x.pn;d=x.dn;return;}p=a.c;d=1;}
static void front(Mv&m,int j){if(j)rotate(m.a.begin(),m.a.begin()+j,m.a.begin()+j+1);m.hint=true;m.fail.reset();}
static void dfpn(int n,int tp,int td){Nd&x=V[n];if(x.pe!=pe){budget--;nexp++;x.pe=pe;x.lm=-1;ensureFull(n);seenN.push_back(n);}Ex*e=cur(n);if(!e->ok){x.pn=INF;x.dn=0;return;}x.path=true;
 while(true){long P1=0;int bi=-1,b1=INF+1,b2=INF+1,bp=0,bj=-1,bp2=INF,bd=0;for(size_t i=0;i<e->mv.size();i++){auto&A=e->mv[i].a;int mp=INF,mp2=INF,mj=-1,md=0;long ds=0;for(size_t j=0;j<A.size();j++){int p,d;val(A[j],p,d);ds+=d;if(p<mp){mp2=mp;mp=p;mj=j;md=d;}else if(p<mp2)mp2=p;if(!p)break;}int di=mp==0?INF:min<long>(ds,INF);P1+=mp;if(mp>0){if(di<b1){b2=b1;b1=di;bi=i;bp=mp;bp2=mp2;bj=mj;bd=md;}else if(di<b2)b2=di;}}
  x.pn=min<long>(P1,INF);x.dn=bi<0?INF:min(b1,INF);if(x.dn==0)x.lm=bi;if(x.pn==0){for(auto&m:e->mv)for(size_t j=0;j<m.a.size();j++){int p,d;val(m.a[j],p,d);if(!p){front(m,j);break;}}break;}
  if(x.dn==0||x.pn>=tp||x.dn>=td||budget<0||bj<0)break;
  int s=e->mv[bi].a[bj].s;int t1=min<long>((long)tp-(x.pn-bp),(long)bp2+1),t2=min(td,b2+1)-b1+bd;if(stall>12)t1=t2=INF;/* two positions that wait for each other: go all the way down once */{int b0=budget;long x0=nexp;dfpn(s,t1,t2);e=cur(n);if(budget==b0)budget--;if(nexp==x0)stall++;else stall=0;}}
 x.path=false;}
static int BUD=getenv("BUD")?atoi(getenv("BUD")):150;static long npn=0,npf=0;
static bool pnMv(int n,int i){ensureFull(n);Ex*e=cur(n);npn++;pe++;budget=BUD;stall=0;seenN.clear();V[n].path=true;bool ok=false;while(true){auto&A=e->mv[i].a;int bp=INF+1,b2=INF,bj=-1;for(size_t j=0;j<A.size();j++){int p,d;val(A[j],p,d);if(p<bp){b2=min(bp,INF);bp=p;bj=j;}else if(p<b2)b2=p;}if(bj<0||bp>=INF)break;if(!bp){front(e->mv[i],bj);ok=true;break;}if(budget<0)break;{int b0=budget;dfpn(A[bj].s,b2+1,INF);e=cur(n);if(budget==b0)budget--;}}V[n].path=false;
 if(!ok){npf++;auto fb=make_shared<Bits>();fb->clear();for(int x:seenN){Ex*z=cur(x);for(int k=0;k<NW;k++)fb->w[k]|=z->b.w[k];}e=own(n,*fb);e->mv[i].fail=fb;e->mv[i].hint=false;}return ok;}
static bool advance_(int n,int i){for(int z=0;z<4;z++){Ex*e=cur(n);Mv&m=e->mv[i];if(m.hint&&m.a.size()){int s=m.a[0].s;if(s==ACC)return true;touch(s);Nd&y=V[s];if(y.st!=3){y.deps.push_back({n,i});if(!y.st){y.st=1;Qu.push_back(s);}return true;}}else if(m.fail&&!hit(*m.fail))return false;if(!pnMv(n,i))return false;}return false;}
static void loseN(int n){vector<int> st{n};while(st.size()){int x=st.back();st.pop_back();if(V[x].st==3)continue;V[x].st=3;auto dp=move(V[x].deps);V[x].deps.clear();for(auto&q:dp){int p=q.first,c=q.second;if(V[p].st==3)continue;Mv&m=cur(p)->mv[c];if(!m.hint||m.a.empty()||m.a[0].s!=x)continue;if(!advance_(p,c)){if(V[p].root>=0)leaks++;else st.push_back(p);}}}}
static void expand(int n){Ex*e=cur(n);vis.push_back(n);V[n].st=2;if(!e->ok){if(V[n].root>=0)leaks+=5;else loseN(n);return;}int k=e->mv.size();for(int i=0;i<k;i++)if(!advance_(n,i)){if(V[n].root>=0)leaks++;else{loseN(n);return;}}}
static vector<int> ord;
// the whole game: number of checks without a (found) answer
static int game(int base,int limit){ep++;vis.clear();leaks=0;Qu.clear();qh=0;for(int r:ord){int n=R[r].nd;touch(n);expand(n);while(qh<Qu.size()){int x=Qu[qh++];if(V[x].st!=1)continue;expand(x);if(base+leaks>limit)return base+leaks;}Qu.clear();qh=0;if(base+leaks>limit)return base+leaks;}return base+leaks;}
static void commitG(){for(auto&x:V){if(x.trid==trial){x.mn=move(x.tr);x.trid=-1;}else if(x.mn.valid){if(hit(x.mn.b))x.mn.valid=false;else for(auto&m:x.mn.mv)if(m.fail&&hit(*m.fail))m.fail.reset();}}}
static set<int> kingSq;static int lineLo,lineHi;
static int K0=1;/* the king's square on the row may be guarded (cD only) */
static int evalLines(){int bad=0;for(auto&l:L)for(int q=l.first-l.second;inner(1,q);q-=l.second){if(B0[q])break;if(!inner(3,q))continue;Pt x=un(q);if(l.second==1||l.second==-1){if(x.first<lineLo||x.first>lineHi)continue;}bool en=false;for(int z=0;z<8;z++){int e=q;do e+=DIRS[z];while(!B[e]||B[e]==10);u8 c=B[e];if(c==5||(z<4&&c==4)||(z>=4&&c==3))en=true;}for(int D:HOPS)if(B[q+D]==2)en=true;if(B[q+N]==1)en=true;if(en&&!(K0&&(l.second==1||l.second==-1)&&kingSq.count(q))){bad+=3;if(VV)printf("  line square (%d,%d) can be entered\n",x.first,x.second);}}return bad;}
static vector<int> hotp;static vector<Bits> hotf;static mt19937 rng;
static void mkRoots(){V.clear();ix.clear();for(size_t r=0;r<R.size();r++){R[r].nd=node(R[r].d,R[r].p);V[R[r].nd].root=r;}}
// ---- xs: exact search for the walls. A SAT solver holds one variable per wall square and piece, one "Black is safe here" variable per
// position reached so far, one variable per answer. A check that the proposed walls allow gets a clause "safe and possible -> some answer",
// with all answers that any walls could give. When every reached position is written down, the walls are complete ; no solution = no walls.
#include <cadical.hpp>
static CaDiCaL::Solver*sol;static int nv=0;static long ncl=0;static const int T=1;
static inline int nw(bool ph=false){int v=++nv;sol->phase(ph?v:-v);return v;}
static inline void cl(initializer_list<int> l){for(int x:l)if(x==T)return;for(int x:l)if(x!=-T)sol->add(x);sol->add(0);ncl++;}
static inline void cl(const vector<int>&l){for(int x:l)if(x==T)return;for(int x:l)if(x!=-T)sol->add(x);sol->add(0);ncl++;}
static const int CC[8]={0,1,2,3,4,5,9,10};static const int NT=getenv("NON")?7:8;// pieces a wall square may hold
static vector<int> nr;// near squares
static int wv[NN][8];static int bl[NN],rq[NN],bq_[NN],wh_[NN],tr_[NN];
struct Ct{int c,o;};// known piece c (o=-1) , or the wall piece that stood on square o (c=0: still there, may be empty ; c=1: has moved, so it is a black piece)
static Ct sy[NN];
struct Ov{int q;Ct t;bool operator==(const Ov&z)const{return q==z.q&&t.c==z.t.c&&t.o==z.t.o;}};typedef vector<Ov> OL;
static inline int lE(const Ct&t){return t.o<0?(t.c==0?T:-T):t.c?-T:wv[t.o][0];}
static inline int lP(const Ct&t){return t.o<0?(t.c==9?T:-T):t.c?-T:wv[t.o][6];}
static inline int lN(const Ct&t){return t.o<0?(t.c==10?T:-T):t.c||NT<8?-T:wv[t.o][7];}
static inline int lW(const Ct&t){return t.o<0?(t.c==9||t.c==10?T:-T):t.c?-T:wh_[t.o];}
static inline int lR(const Ct&t){return t.o<0?(t.c==0||t.c==10?T:-T):t.c?-T:tr_[t.o];}// see-through when the knights are gone
static inline int lB(const Ct&t){return t.o<0?(t.c>=1&&t.c<=5?T:-T):t.c?T:bl[t.o];}
static inline int lT(const Ct&t,int c){return t.o<0?(t.c==c?T:-T):wv[t.o][c];}
static inline int lO(const Ct&t){return t.o<0?(t.c==4||t.c==5?T:-T):rq[t.o];}
static inline int lD(const Ct&t){return t.o<0?(t.c==3||t.c==5?T:-T):bq_[t.o];}
struct An2{int v,to;int e,t;};struct En{int q,f,t,c;vector<An2> a;vector<int> cm;};
struct Node2{OL o;Pos p;int s,root=-1;vector<En> en;long seen=-1;};static deque<Node2> D2;static unordered_map<string,int> ix2;static unordered_set<string> rk2;
static string key2(const OL&o,const Pos&p){string s;auto ad=[&](int v){s.push_back(v&255);s.push_back((v>>8)&255);};for(auto&x:o){ad(x.q);ad(x.t.c);ad(x.t.o+1);}ad(p.k);ad(p.a);ad(p.b);s.push_back(p.t);return s;}
static int node2(const OL&o,const Pos&p){string k=key2(o,p);auto it=ix2.find(k);if(it!=ix2.end())return it->second;int i=D2.size();ix2[k]=i;D2.emplace_back();D2[i].o=o;D2[i].p=p;D2[i].s=nw();return i;}
static Ct base0(int q){return nix[q]>=0?Ct{0,q}:Ct{B0[q]==6?0:B0[q],-1};}
// symbolic board: sy = base + changes ; P holds the queens and the king
struct SU{int q;Ct t;};static vector<SU> sst;
static inline void sset(int q,Ct t){if(q<0||q>=NN){fprintf(stderr,"sset %d\n",q);abort();}sst.push_back({q,sy[q]});sy[q]=t;}
static inline void sundo(size_t n){while(sst.size()>n){sy[sst.back().q]=sst.back().t;sst.pop_back();}}
static bool pathE(int a,int D,int b,vector<int>&cm){for(int i=a+D;i!=b;i+=D){if(!inner(1,i))return false;int l=lE(sy[i]);if(l==-T)return false;if(l!=T)cm.push_back(l);}return true;}// squares strictly between are empty
static int dirTo(int a,int b){int dx=b%N-a%N,dy=b/N-a/N;if((!dx&&!dy)||(dx&&dy&&abs(dx)!=abs(dy)))return 0;return (dx>0)-(dx<0)+N*((dy>0)-(dy<0));}
// lines through which a white piece attacks k : false = attacked for sure ; else clauses (each an OR of literals) that must hold
static bool safeK(int k,const Pos&p,vector<vector<int>>&cs){if(!inner(6,k))return false;for(int D:HOPS){int l=lN(sy[k+D]);if(l==T)return false;if(l!=-T)cs.push_back({-l});}for(int D:LOW){int l=lP(sy[k+D]);if(l==T)return false;if(l!=-T)cs.push_back({-l});}
 for(int s:{p.a,p.b}){if(s<=1)continue;int D,e;if(s>=1000){e=s-1000;D=dirTo(k,e);if(!D)continue;}else{auto&l=L[s-2];e=l.first;D=l.second;if((D==1||D==-1)?k/N!=e/N:k%N!=e%N)continue;}
  vector<int> c;bool ok=false;for(int i=k+D;i!=e;i+=D){int l=lE(sy[i]);if(l==-T){ok=true;break;}if(l!=T)c.push_back(-l);}if(ok)continue;if(c.empty())return false;cs.push_back(c);}return true;}
static int JM=16;// longest way of a wall piece: 16 for the planned checks ("also"), then env JM (6)
struct Cand{int e,t;vector<int> cm;};// answer e -> t with its conditions (without the safety of the king)
static void capt(int t,bool block,vector<Cand>&o,const vector<int>&c0){ // black pieces that can come to t
 for(int z=0;z<8;z++){vector<int> cm=c0;int i=t,un=0;while(true){i+=DIRS[z];if(!inner(1,i)||un>JM)break;Ct x=i==P.k?Ct{6,-1}:sy[i];int l=z<4?lO(x):lD(x);if(l!=-T){Cand c{i,t,cm};if(l!=T)c.cm.push_back(l);o.push_back(c);}int em=lE(x);if(em==-T)break;if(em!=T){cm.push_back(em);un++;}}}
 for(int D:HOPS){int l=lT(sy[t+D],2);if(l!=-T){Cand c{t+D,t,c0};if(l!=T)c.cm.push_back(l);o.push_back(c);}}
 if(block){int l=lT(sy[t+N],1);if(l!=-T){Cand c{t+N,t,c0};if(l!=T)c.cm.push_back(l);o.push_back(c);}}else for(int D:HIGH){int l=lT(sy[t+D],1);if(l!=-T){Cand c{t+D,t,c0};if(l!=T)c.cm.push_back(l);o.push_back(c);}}}
// all answers in the position on the symbolic board ; m = the check just given
static void cands(const M&m,vector<Cand>&o){int k=P.k;for(int D:DIRS){int t=k+D;int b=lB(sy[t]);if(b==T||(sy[t].o<0&&sy[t].c==8))continue;Cand c{k,t,{}};if(b!=-T)c.cm.push_back(-b);o.push_back(c);}
 bool dir=false;if(!m.q){if(m.c==10){for(int D:HOPS)if(k+D==m.t)dir=true;}else for(int D:LOW)if(k+D==m.t)dir=true;if(dir){capt(m.t,false,o,{});return;}}
 int e=-1,D=0;if(m.q){if(m.t>=0){e=m.t;D=dirTo(k,e);}else{auto&l=L[-m.t-2];e=l.first;D=l.second;}}else{D=dirTo(k,m.f);e=-1;int i=m.f;while(D){i+=D;if(P.a==1000+i||P.b==1000+i){e=i;break;}if(sy[i].o<0&&sy[i].c==8){e=i;break;}if(!inner(1,i)){D=0;break;}if(lE(sy[i])==-T){D=0;break;}}}
 if(!D||e<0)return;vector<int> c;for(int i=k+D;i!=e;i+=D){int l=lE(sy[i]);if(l==-T)return;if(inner(4,i))capt(i,true,o,l==T?vector<int>{}:vector<int>{l});}
 if(sy[e].o<0&&sy[e].c==13)capt(e,false,o,{});}
static bool condM(const Pos&p,const M&m,vector<int>&cm){auto ad=[&](int l){if(l==-T)return false;if(l!=T)cm.push_back(l);return true;};int k=p.k;
 if(!m.q){bool dir=false;if(m.c==10){for(int D:HOPS)if(k+D==m.t)dir=true;if(!ad(-lW(sy[m.t]))||!ad(lN(sy[m.f])))return false;}else{for(int D:LOW)if(k+D==m.t)dir=true;if(!ad(lP(sy[m.f])))return false;if(m.t==m.f+N){if(!ad(lE(sy[m.t])))return false;}else if(!ad(lB(sy[m.t])))return false;}
  if(!dir){int D=dirTo(k,m.f);if(!D)return false;if(!pathE(k,D,m.f,cm))return false;int i=m.f;while(true){i+=D;if(p.a==1000+i||p.b==1000+i||(sy[i].o<0&&sy[i].c==8))break;if(!inner(1,i))return false;int l=lE(sy[i]);if(!ad(l))return false;}}return true;}
 if(m.t<0){auto&l=L[-m.t-2];return pathE(k,l.second,l.first,cm);}
 int D=dirTo(k,m.t);if(!D||!pathE(k,D,m.t,cm))return false;if(!ad(-lW(sy[m.t])))return false;int s=m.q==1?p.a:p.b,e,E;if(s>=1000){e=s-1000;E=dirTo(m.t,e);}else{e=L[s-2].first;E=L[s-2].second;}return E&&pathE(m.t,E,e,cm);}
static void symM(const M&m){if(!m.q){Ct w=m.c==10?Ct{10,-1}:Ct{9,-1};sset(m.f,{0,-1});sset(m.t,w);}else{int&s=m.q==1?P.a:P.b;int o=s;if(s>=1000)sset(s-1000,{0,-1});if(m.t>=0){sset(m.t,{13,-1});s=1000+m.t;}else s=-m.t;if(!(o==stepPre&&s==stepPost))P.t|=1;}}
static void symB(int e,int t){if(e==P.k){P.k=t;sset(t,{0,-1});}else{Ct x=sy[e];if(x.o>=0)x.c=1;sset(e,{0,-1});sset(t,x);}if(P.a==1000+t)P.a=0;if(P.b==1000+t)P.b=0;}
static OL curO(const OL&d,size_t from){OL r;auto ad=[&](int q){for(auto&x:r)if(x.q==q)return;Ct b=base0(q);if(sy[q].c==b.c&&sy[q].o==b.o)return;r.push_back({q,sy[q]});};for(auto&x:d)ad(x.q);for(size_t i=from;i<sst.size();i++)ad(sst[i].q);sort(r.begin(),r.end(),[](const Ov&a,const Ov&b){return a.q<b.q;});return r;}
static long nenc=0;
static void encode(int n,const M&m){OL d=D2[n].o;Pos p0=D2[n].p;P=p0;size_t s0=sst.size();for(auto&x:d)sset(x.q,x.t);size_t s1=sst.size();En en{m.q,m.f,m.t,m.c,{}};vector<int> cm;
 if(!condM(P,m,cm)){fprintf(stderr,"condM false %s\n",mvs(m).c_str());exit(3);}symM(m);vector<Cand> c;cands(m,c);en.cm=cm;vector<int> big{-D2[n].s};for(int l:cm)big.push_back(-l);Pos p1=P;set<pair<int,int>> dn;nenc++;
 for(auto&a:c){size_t s2=sst.size();symB(a.e,a.t);vector<vector<int>> cs;if(safeK(P.k,P,cs)){int to=-2;if(P.a==0||P.b==0)P.t&=2;if(P.a>P.b)swap(P.a,P.b);OL o=curO(d,s1);if(endKind[P.k]==1){vector<pair<int,u8>> f;for(auto&x:o)f.push_back({x.q,1});if(endVal(f))to=-1;}else if(!endKind[P.k]){if(rk2.count(key2(o,P)))to=-1;else to=node2(o,P);}
   if(to>-2){int v=nw();for(int l:a.cm)cl({-v,l});for(auto&q:cs){vector<int> z=q;z.push_back(-v);cl(z);}if(to>=0)cl({-v,D2[to].s});big.push_back(v);en.a.push_back({v,to,a.e,a.t});}}
  sundo(s2);P=p1;}
 cl(big);sundo(s0);D2[n].en.push_back(en);}

int main(int n,char**v){{mt19937_64 zr(77);for(int c=0;c<16;c++)for(int i=0;i<NN;i++)Zb[c][i]=(c==0||c==6||c==13)?0:zr();}ifstream f(v[1]);double secs=n>2?atof(v[2]):0;int seed=n>3?atoi(v[3]):1;string t;map<Pt,char> fl,fx;vector<int> TR,SR;int HL=-999,HR=999;int bx[4]={-99,-99,99,99};map<pair<int,char>,int> cols;vector<string> hdr;auto addc=[&](Q q,int y){if(q.t!='U'&&q.t!='D')return;auto it=cols.find({q.i,q.t});if(it==cols.end())cols[{q.i,q.t}]=y;else it->second=q.t=='U'?min(it->second,y):max(it->second,y);};
 {string l;ifstream g(v[1]);while(getline(g,l)){if(l.size()&&l[0]!='F')hdr.push_back(l);}}
 while(f>>t){if(t=="S"){int l;Strand s;string z;f>>l>>s.e.first>>s.e.second>>z>>s.X.t>>s.X.i>>s.Y.t>>s.Y.i;s.ctx=z=="J";for(int i=0;i<l;i++){St q;string w;f>>q.k.first>>q.k.second>>w;if(w=="N"){q.ty=0;f>>q.f.first>>q.f.second>>q.t.first>>q.t.second;}else if(w=="E")q.ty=3;else{q.ty=w=="X"?1:2;f>>q.q.t>>q.q.i;addc(q.q,q.k.second);}s.s.push_back(q);}G.push_back(s);}
  else if(t=="F"||t=="Z"){int x,y;char q;f>>x>>y>>q;(t=="F"?fl:fx)[{x,y}]=q;}else if(t=="O"){int x,y;f>>x>>y;fx[{x,y}]='.';}else if(t=="C"){Q q;int st;f>>q.t>>q.i>>st;addc(q,st);}else if(t=="ROWS"){int m,q;f>>m;while(m--){f>>q;TR.push_back(q);}f>>m;while(m--){f>>q;SR.push_back(q);}}else if(t=="HALF")f>>HL>>HR;else if(t=="BOX"){for(int i=0;i<4;i++)f>>bx[i];}}
 for(auto&g:G)if((g.X.t=='D'&&g.X.i==-1)||(g.Y.t=='D'&&g.Y.i==-1))K0=1;if(getenv("K0"))K0=atoi(getenv("K0"));
 if(getenv("QUICK")){vector<Strand> H;for(auto&g:G){bool e=false,wr=g.X.t=='A'&&g.Y.t=='A';for(auto&x:g.s)if(x.ty==3)e=true;bool line=false;for(auto&c:cols)if(c.first.first==-1)line=true;if(line&&wr&&!e&&!g.ctx)continue;H.push_back(g);}G=H;}
 auto rowT=[&](int y){return count(TR.begin(),TR.end(),y)>0;};auto rowS=[&](int y){return count(SR.begin(),SR.end(),y)>0;};auto rowO=[&](int y){return rowT(y)||rowS(y);};
 static const char*UNC=".pnbrqk..PN";auto code=[&](char c)->int{switch(c){case'.':return 0;case'p':return 1;case'n':return 2;case'b':return 3;case'r':return 4;case'q':return 5;case'P':return 9;case'N':return 10;}cerr<<"piece "<<c<<"\n";exit(1);};
 auto dfl=[&](Pt p){return rowO(p.second-1)&&!rowO(p.second)?'P':'p';};
 for(int i=0;i<NN;i++){Pt p=un(i);char c=dfl(p);auto it=fl.find(p);if(it!=fl.end())c=it->second;auto i2=fx.find(p);if(i2!=fx.end())c=i2->second;if(rowO(p.second)&&p.first>=HL&&p.first<=HR)c='.';for(auto&z:cols)if(z.first.first==p.first&&(z.first.second=='U'?p.second>=z.second:p.second<=z.second))c='.';B0[i]=code(c);}
 set<Pt> open;for(auto&g:G){for(auto&s:g.s){open.insert(s.k);B0[id(s.k)]=0;kingSq.insert(id(s.k));if(!s.ty){open.insert(s.f);open.insert(s.t);B0[id(s.f)]=B0[id(s.t)]=0;}}open.insert(g.e);B0[id(g.e)]=0;}for(auto&g:G){set<Pt> se;for(auto&s:g.s)if(!s.ty){if(!se.count(s.f))B0[id(s.f)]=10;se.insert(s.f);se.insert(s.t);}}
 for(int y=-H0+1;y<N-H0-1;y++){if(rowT(y)&&HR>90)L.push_back({id({N-H0-1,y}),1});if(rowS(y)&&HL<-90)L.push_back({id({-H0,y}),-1});}for(auto&c:cols)L.push_back(c.first.second=='U'?make_pair(id({c.first.first,N-H0-1}),N):make_pair(id({c.first.first,-H0}),-N));
 for(int i=0;i<NN;i++)if(!inner(1,i))B0[i]=B0[i]?1:8;for(auto&l:L)B0[l.first]=8;memcpy(B.a,B0,NN);
 auto slot=[&](Q q)->int{if(q.t=='g')return 0;if(q.t=='A')return 1;for(size_t l=0;l<L.size();l++){Pt e=un(L[l].first);int D=L[l].second;if((q.t=='R'&&D==1&&e.second==q.i)||(q.t=='L'&&D==-1&&e.second==q.i)||(q.t=='U'&&D==N&&e.first==q.i)||(q.t=='D'&&D==-N&&e.first==q.i))return l+2;}return 1;};
 int qs=-1,qk=-1;for(size_t a=0;a<G.size()&&qs<0;a++)for(size_t k=0;k<G[a].s.size();k++)if(G[a].s[k].ty==1||G[a].s[k].ty==2){qs=a;qk=k;break;}
 map<Pt,vector<int>> starts;for(size_t a=0;a<G.size();a++)if(G[a].s.size())starts[G[a].s[0].k].push_back(a);
 if(qs>=0){auto&s=G[qs].s[qk];Q pre=s.ty==1?G[qs].X:G[qs].Y,oth=s.ty==1?G[qs].Y:G[qs].X;stepPre=slot(pre);stepPost=slot(s.q);int o=slot(oth);outRight={stepPost,o};if((s.q.t=='L'||s.q.t=='R')&&o>1){LO=o;}else if(s.q.t=='U'||s.q.t=='D'){room=true;for(size_t l=0;l<L.size();l++)if((L[l].second==N||L[l].second==-N)&&un(L[l].first).first==s.q.i)postSet.insert(l+2);}}else outRight={slot(G[0].X),slot(G[0].Y)};
 {vector<char> used(G.size(),0);int a=qs;if(a<0)for(size_t i=0;i<G.size();i++)if(!G[i].ctx){a=i;break;}used[a]=1;Pt e=G[a].e;for(int it=0;it<9;it++){int nx=-1;for(int s:starts[e])if(!used[s]){nx=s;if(!G[s].ctx)break;}if(nx<0){endKind[id(e)]=1;break;}if(G[nx].ctx){for(auto&s:G[nx].s)endKind[id(s.k)]=1;break;}used[nx]=1;e=G[nx].e;}}
 auto addR=[&](Root r){if(r.p.a>r.p.b){swap(r.p.a,r.p.b);if(r.ty==1||r.ty==2)r.ty=3-r.ty;}unsigned long k=keyOf(r.d,r.p);/* a fork has two planned steps from one position, both must be tested */static set<array<unsigned long,3>> RS;if(!RS.insert({k,(unsigned long)(r.ty==0?r.f:r.ty),(unsigned long)(r.ty==0?r.t:0)}).second)return;RK.insert(k);R.push_back(r);};
 for(size_t a=0;a<G.size();a++){auto&g=G[a];if(g.ctx)continue;P={0,slot(g.X),slot(g.Y),0};bool wrong=LO&&P.a!=LO&&P.b!=LO;if(wrong)P.t=2;bool post=false;map<int,u8> d;for(size_t k=0;k<g.s.size();k++){auto&s=g.s[k];if(s.ty==3)break;P.k=id(s.k);if(endKind[P.k]||(wrong&&post))break;Root r;for(auto&x:d)r.d.push_back(x);r.p=P;r.ty=wrong?3:s.ty;r.f=id(s.f);r.t=id(s.t);r.nx=id(k+1<g.s.size()?g.s[k+1].k:g.e);char b[80];sprintf(b,"s%zu k%zu K(%d,%d)%s",a,k,s.k.first,s.k.second,wrong?" unguarded":"");r.name=b;if(s.ty==1||s.ty==2)r.slot=slot(s.q);addR(r);
   if(s.ty==0){auto put=[&](int q,u8 c){if(c==B0[q])d.erase(q);else d[q]=c;};put(r.f,0);put(r.t,10);}else{(s.ty==1?P.a:P.b)=r.slot;post=true;}}}
 if(!getenv("NOX")&&STRICT!=2){auto base=R;for(auto&r:base)if(!(r.p.t&2)&&r.p.a&&r.p.b)for(int w=0;w<2;w++){Root q=r;q.ty=3;(w?q.p.b:q.p.a)=0;q.name+=w?" only a":" only b";if(LO){bool post=r.p.a==stepPost||r.p.b==stepPost;int al=w?q.p.a:q.p.b;if(!post&&al!=LO)continue;}addR(q);}}
 if(LO&&!getenv("NOX")){// entered without the guard, all the way to the step
  auto base=R;Pos z;string qn="s"+to_string(qs)+" ";for(auto&r:base)if((!getenv("QUICK")||r.name.compare(0,qn.size(),qn)==0)&&!(r.p.t&2)&&(r.p.a==LO||r.p.b==LO)&&(r.p.a==stepPre||r.p.b==stepPre)){for(int w=0;w<3;w++){if(getenv("NOX3")&&w)continue;Root q=r;q.ty=3;q.p.a=w==2?LO:1;q.p.b=w==0?1:0;q.p.t=w==2?0:2;q.name+=w==0?" unguarded":w==1?" unguarded, one queen":" one queen";addR(q);}}}
 int x0b=99,x1b=-99,yl=99,yh=-99;for(auto&p:open){x0b=min(x0b,p.first);x1b=max(x1b,p.first);yl=min(yl,p.second);yh=max(yh,p.second);}lineLo=x0b-6;lineHi=x1b+6;
 auto fixedOpen=[&](Pt q){if(q.first<bx[0]||q.first>bx[2]||q.second<bx[1]||q.second>bx[3])return true;if(open.count(q)||fx.count(q))return true;if(rowO(q.second)&&q.first>=HL&&q.first<=HR)return true;for(auto&z:cols)if(z.first.first==q.first&&(z.first.second=='U'?q.second>=z.second:q.second<=z.second))return true;return false;};
 set<Pt> ns;for(auto&p:open)for(int dx=-3;dx<=3;dx++)for(int dy=-3;dy<=3;dy++){Pt q{p.first+dx,p.second+dy};if(!fixedOpen(q))ns.insert(q);}vector<int> near;for(auto&p:ns)near.push_back(id(p));
 // ---- exact search. args: file secs seed out
 sol=new CaDiCaL::Solver;sol->set("quiet",1);sol->set("lucky",0);sol->set("seed",seed);nv=1;sol->add(1);sol->add(0);nr=near;for(size_t i=0;i<near.size();i++)nix[near[i]]=i;struct timespec ts;auto now=[&](){clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&ts);return ts.tv_sec+1e-9*ts.tv_nsec;};double t0=now();
 for(int q:near){int c0=B0[q]==10&&NT<8?0:B0[q];vector<int> a;for(int c=0;c<NT;c++)wv[q][c]=nw(CC[c]==c0);for(int c=0;c<NT;c++){a.push_back(wv[q][c]);for(int d=0;d<c;d++)cl({-wv[q][c],-wv[q][d]});}cl(a);
  auto orv=[&](initializer_list<int> z){int v=nw(false);bool ph=false;vector<int> y{-v};for(int c:z){if(c>=NT)continue;y.push_back(wv[q][c]);cl({v,-wv[q][c]});if(CC[c]==c0)ph=true;}cl(y);sol->phase(ph?v:-v);return v;};
  bl[q]=orv({1,2,3,4,5});rq[q]=orv({4,5});bq_[q]=orv({3,5});wh_[q]=orv({6,7});tr_[q]=orv({0,7});}
 for(int i=0;i<NN;i++)sy[i]=base0(i);int cbad=0;
 for(auto&l:L)for(int q=l.first-l.second;inner(1,q);q-=l.second){if(B0[q]&&nix[q]<0)break;if(!inner(3,q))continue;Pt x=un(q);if(l.second==1||l.second==-1){if(x.first<lineLo||x.first>lineHi)continue;if(K0&&kingSq.count(q))continue;}
  for(int z=0;z<8;z++){vector<int> c;int e=q;while(true){e+=DIRS[z];if(!inner(1,e))break;Ct t=sy[e];if(t.o<0&&(t.c==0||t.c==10))continue;int s=z<4?lO(t):lD(t);if(s==T){if(c.empty())cbad++;cl(c);}else if(s!=-T){c.push_back(-s);cl(c);c.pop_back();}int em=lR(t);if(em==-T)break;c.push_back(-em);}}
  for(int D:HOPS){int s=lT(sy[q+D],2);if(s==T)cbad++;else if(s!=-T)cl({-s});}int s=lT(sy[q+N],1);if(s==T)cbad++;else if(s!=-T)cl({-s});}
 vector<int> rt;for(auto&r:R){OL o;for(auto&x:r.d)if(base0(x.first).c!=x.second||nix[x.first]>=0)o.push_back({x.first,{x.second,-1}});sort(o.begin(),o.end(),[](const Ov&a,const Ov&b){return a.q<b.q;});rk2.insert(key2(o,r.p));rt.push_back(node2(o,r.p));}
 int rbad=0;auto plan=[&](Root&r,OL o){P=r.p;for(auto&x:o)sset(x.q,x.t);vector<vector<int>> cs;if(!safeK(P.k,P,cs)){rbad++;printf("%s in check\n",r.name.c_str());}for(auto&c:cs)cl(c);
  if(r.ty!=3){M m=r.ty?M{r.ty,0,-r.slot,0}:M{0,r.f,r.t,10};symM(m);Pos p1=P;size_t s1=sst.size();vector<Cand> c;cands(m,c);bool got=false;for(auto&a:c){symB(a.e,a.t);cs.clear();bool sf=safeK(P.k,P,cs);if(a.e==r.p.k&&a.t==r.nx){if(sf){got=true;for(auto&q:cs)cl(q);for(int l:a.cm)cl({l});}}else if(sf){vector<int> z;for(int l:a.cm)z.push_back(-l);for(auto&q:cs){if(q.size()==1)z.push_back(-q[0]);else{int u=nw();for(int l:q)cl({-u,-l});z.push_back(u);}}bool nt=false;for(int l:z)if(l!=-T)nt=true;if(!nt){rbad++;Pt e=un(a.e),t=un(a.t);printf("%s also (%d,%d)-(%d,%d)\n",r.name.c_str(),e.first,e.second,t.first,t.second);}else cl(z);}sundo(s1);P=p1;}if(!got){rbad++;printf("%s next step illegal\n",r.name.c_str());}}
  sundo(0);};
 for(size_t i=0;i<R.size();i++){cl({D2[rt[i]].s});plan(R[i],D2[rt[i]].o);}
 // the corridor strands (J) next to the piece: there too every planned check must leave one answer only (JT=1), no piece of the room may take the knight
 if(getenv("JT"))for(size_t a=0;a<G.size();a++){auto&g=G[a];if(!g.ctx)continue;bool by=false;for(auto&h:G)if(!h.ctx&&(h.s[0].k==g.e||h.e==g.s[0].k))by=true;if(!by)continue;map<int,u8> d;for(size_t k=0;k<g.s.size();k++){auto&s=g.s[k];if(s.ty)break;Root r;for(auto&x:d)r.d.push_back(x);r.p={id(s.k),slot(g.X),slot(g.Y),0};if(r.p.a>r.p.b)swap(r.p.a,r.p.b);r.ty=0;r.f=id(s.f);r.t=id(s.t);r.slot=0;r.nd=0;r.nx=id(k+1<g.s.size()?g.s[k+1].k:g.e);r.name="corridor K("+to_string(s.k.first)+","+to_string(s.k.second)+")";
   OL o;for(auto&x:r.d)if(base0(x.first).c!=x.second||nix[x.first]>=0)o.push_back({x.first,{x.second,-1}});sort(o.begin(),o.end(),[](const Ov&a,const Ov&b){return a.q<b.q;});plan(r,o);auto put=[&](int q,u8 c){if(c==B0[q])d.erase(q);else d[q]=c;};put(r.f,0);put(r.t,10);}}
 if(cbad||rbad){printf("%s NO: %d line squares, %d steps cannot be mended\n",v[1],cbad,rbad);if(!getenv("GO"))return 2;}

 // loop: walls from the solver -> the game with these walls (persistent graph of sag) -> for every leak a finite refutation -> its checks become clauses
 if(getenv("CHK")){for(int q:near)for(int c=0;c<NT;c++)if(B0[q]==CC[c])sol->assume(wv[q][c]);int r=sol->solve();printf("CHK %d\n",r);if(r==20)for(int q:near)for(int c=0;c<NT;c++)if(B0[q]==CC[c]&&sol->failed(wv[q][c])){Pt x=un(q);printf("  (%d,%d) = %c (file %c)\n",x.first,x.second,UNC[CC[c]],UNC[B0[q]]);}return 0;}
 JM=getenv("JM")?atoi(getenv("JM")):6;
 vector<char> val;long it=0,nref=0,unk=0;int res=0;bool LG=getenv("LOG")!=0;double ts0=0,tg=0;int leaksN=0,RB=getenv("RB")?atoi(getenv("RB")):300,MR=getenv("MR")?atoi(getenv("MR")):30;
 class Tr:public CaDiCaL::Terminator{public:function<bool()> f;bool terminate()override{return f();}}tr;double dl=secs;vector<int> as;/* extra wishes */tr.f=[&]{return now()-t0>dl;};sol->connect_terminator(&tr);
 for(size_t r=0;r<R.size();r++)ord.push_back(r);mkRoots();vector<u8> prev(B0,B0+NN);bool first=true;int bestL=1<<30;vector<u8> bestB(B0,B0+NN);
 set<pair<int,int>> dn2;// (concrete node, symbolic node) already written down in this round
 function<void(int,int)> extr=[&](int c,int sn){if(!dn2.insert({c,sn}).second)return;ensureFull(c);Ex*e=cur(c);if(!e->ok)return;int bi=-1;size_t bs=1e9;for(size_t i=0;i<e->mv.size();i++){bool all=true;for(auto&a:e->mv[i].a){int p,d;::val(a,p,d);if(d){all=false;break;}}if(all&&e->mv[i].a.size()<bs){bs=e->mv[i].a.size();bi=i;}}if(V[c].pe==pe&&V[c].lm>=0)bi=V[c].lm;if(bi<0){fprintf(stderr,"no refuting check\n");return;}
  M m=e->mv[bi].m;vector<An> an=e->mv[bi].a;int en=-1;for(size_t z=0;z<D2[sn].en.size();z++){auto&x=D2[sn].en[z];if(x.q==m.q&&x.f==m.f&&x.t==m.t&&x.c==m.c)en=z;}if(en<0){encode(sn,m);en=D2[sn].en.size()-1;}for(auto&a:an){if(a.s<0)continue;int to=-3;for(auto&z:D2[sn].en[en].a)if(z.e==a.f&&z.t==a.t)to=z.to;if(to>=0)extr(a.s,to);}};
 bool guess=false;int bud0=BUD;auto run=[&](){res=0;leaksN=0;BUD=bud0;while(true){it++;double a0=now();for(int l:as)sol->assume(l);res=sol->solve();ts0+=now()-a0;if(res!=10)break;val.assign(nv+1,0);for(int i=1;i<=nv;i++)val[i]=sol->val(i)>0;for(int q:near)for(int c=0;c<NT;c++)if(val[wv[q][c]])B0[q]=CC[c];memcpy(B.a,B0,NN);
  double g0=now();chg.clear();if(!first){for(int q:near)if(prev[q]!=B0[q])chg.push_back(nix[q]);}else first=false;memcpy(prev.data(),B0,NN);trial++;leaksN=game(0,1<<30);
  if(leaksN<bestL){bestL=leaksN;bestB.assign(B0,B0+NN);}
  vector<pair<int,int>> lk;for(size_t r=0;r<R.size();r++){Ex*e=cur(R[r].nd);for(size_t i=0;i<e->mv.size();i++)if(!e->mv[i].hint)lk.push_back({(int)r,(int)i});}
  if(LG&&(it%50==0||lk.empty()))printf("it %ld leaks %zu changed %zu refutations %ld unknown %ld checks %ld symbolic %zu vars %d clauses %ld | solve %.1f game %.1f all %.1fs\n",it,lk.size(),chg.size(),nref,unk,nenc,D2.size(),nv,ncl,ts0,tg,now()-t0),fflush(stdout);
  if(lk.empty()){tg+=now()-g0;break;}
  ep++;pe++;dn2.clear();int got=0;shuffle(lk.begin(),lk.end(),rng);size_t okc=0;long ne0=nenc;for(int bb=RB;nenc==ne0&&okc<lk.size()&&bb<=RB*256;bb*=4)for(auto&z:((void)(okc=0),(void)(got=0),lk)){if(got>=MR)break;int c=R[z.first].nd;ensureFull(c);Ex*e=cur(c);V[c].path=true;budget=bb;stall=0;bool ref=false,safe=false;while(true){auto&A=e->mv[z.second].a;int bp=INF+1,b2=INF,bj=-1;for(size_t j=0;j<A.size();j++){int p,d;::val(A[j],p,d);if(p<bp){b2=min(bp,INF);bp=p;bj=j;}else if(p<b2)b2=p;}if(bj<0||bp>=INF){ref=true;break;}if(!bp){front(e->mv[z.second],bj);safe=true;break;}if(budget<0)break;{int b0=budget;dfpn(A[bj].s,b2+1,INF);e=cur(c);if(budget==b0)budget--;}}V[c].path=false;
    if(safe){okc++;continue;}if(!ref){unk++;continue;}got++;nref++;M m=e->mv[z.second].m;vector<An> an=e->mv[z.second].a;int sn=rt[z.first],en=-1;for(size_t y=0;y<D2[sn].en.size();y++){auto&x=D2[sn].en[y];if(x.q==m.q&&x.f==m.f&&x.t==m.t&&x.c==m.c)en=y;}if(en<0){encode(sn,m);en=D2[sn].en.size()-1;}for(auto&a:an){if(a.s<0)continue;int to=-3;for(auto&y:D2[sn].en[en].a)if(y.e==a.f&&y.t==a.t)to=y.to;if(to>=0)extr(a.s,to);}}
  commitG();chg.clear();if(V.size()>80000)mkRoots();tg+=now()-g0;if(!got&&okc==lk.size()){int b1=BUD;BUD=max(BUD,20000);for(int z=0;z<4&&(leaksN=game(0,1<<30));z++);BUD=b1;leaksN=0;break;}if(!got){if(BUD<bud0*30){BUD*=4;mkRoots();chg.clear();continue;}BUD=bud0;/* neither proved nor refuted: leave these walls (guess, so a later NO is not a proof) */{int nb=0;for(auto&z:lk){Ex*e=cur(R[z.first].nd);auto&m=e->mv[z.second];if(!m.fail)continue;vector<int> c;for(int q:near)if(m.fail->has(nix[q]))for(int k=0;k<NT;k++)if(B0[q]==CC[k])c.push_back(-wv[q][k]);if(c.size()){cl(c);nb++;guess=true;}}if(!nb){printf("stuck: leaks without refutation\n");break;}}}if(now()-t0>dl){res=0;break;}}};
 if(fl.size()&&(getenv("SLIM")||getenv("CUT")||getenv("DUMP"))){/* finished walls in the file: begin with exactly these */for(int q:near)for(int c=0;c<NT;c++)if(B0[q]==CC[c])as.push_back(wv[q][c]);dl=60;bud0=20000;run();bud0=getenv("BUD")?atoi(getenv("BUD")):150;if(LG)printf("the walls of the file: %s\n",res==10&&!leaksN?"good":"not good");as.clear();dl=secs;if(res!=10||leaksN){mkRoots();chg.clear();run();}}else run();
 function<void()> save=[&]{ofstream o(v[4]);for(auto&l:hdr)o<<l<<"\n";for(int q=0;q<NN;q++){if(!inner(1,q))continue;Pt p=un(q);if(open.count(p)||fx.count(p))continue;bool ln=rowO(p.second)&&p.first>=HL&&p.first<=HR;for(auto&z:cols)if(z.first.first==p.first&&(z.first.second=='U'?p.second>=z.second:p.second<=z.second))ln=true;if(ln)continue;char c=UNC[B0[q]];if(c!=dfl(p))o<<"F "<<p.first<<" "<<p.second<<" "<<c<<"\n";}};
 // SLIM=secs: walls found; now fewer holes and fewer white wall pieces, so that Black's set of positions gets small (TRY=secs for one trial)
 if(getenv("SLIM")&&res==10&&!leaksN&&n>4){double end=now()-t0+atof(getenv("SLIM")),tl=getenv("TRY")?atof(getenv("TRY")):15;vector<u8> cu(B0,B0+NN);save();auto bad=[&](vector<int>&l,vector<int>&keep){l.clear();keep.clear();for(int q:near){if(cu[q]==0)l.push_back(-wv[q][0]);else keep.push_back(-wv[q][0]);if(cu[q]>=9)l.push_back(-wh_[q]);else keep.push_back(-wh_[q]);}shuffle(l.begin(),l.end(),rng);};vector<int> l,kp;bad(l,kp);size_t k=max<size_t>(1,l.size()/2);
  while(k&&now()-t0<end){bool any=false;for(size_t a=0;a<l.size()&&now()-t0<end;){as=kp;for(size_t i=a;i<min(l.size(),a+k);i++)as.push_back(l[i]);dl=min(end,now()-t0+tl);double z0=now();run();bool ok=res==10&&!leaksN;if(LG)printf("slim %zu of %zu: %s %.1fs\n",k,l.size(),ok?"yes":res==20?"no":"time",now()-z0),fflush(stdout);if(ok){cu.assign(B0,B0+NN);save();bad(l,kp);any=true;k=min(k,max<size_t>(1,l.size()/2));a=0;if(l.empty())break;}else a+=k;}if(l.empty())break;if(!any||k>1)k/=2;}
  memcpy(B0,cu.data(),NN);res=10;leaksN=0;as.clear();}
 // DUMP=file: Black's set of positions for the walls found, as small as a greedy search makes it (LM: size of the subtrees it may replace), in the format of exp
 auto minset=[&](int LM,vector<int>&out){int bs=BUD;BUD=20000;unordered_set<int> S;vector<int> qu;for(auto&r:R)if(S.insert(r.nd).second)qu.push_back(r.nd);unordered_map<int,int> bad;unordered_set<int> path;long work=0;static long WL=getenv("WL")?atol(getenv("WL")):1500;
  function<int(int,int,vector<int>&)> cost=[&](int n,int lim,vector<int>&add)->int{if(S.count(n)||path.count(n))return 0;if(lim<=0)return INF;for(int x:add)if(x==n)return 0;auto it=bad.find(n);if(it!=bad.end()&&it->second>=lim)return INF;if(++work>WL)return INF;ensureFull(n);Ex*e=cur(n);if(!e->ok){bad[n]=INF;return INF;}vector<Mv> mv=e->mv;int tot=1;size_t a0=add.size();add.push_back(n);
   for(auto&m:mv){int best=INF;vector<int> ba;if(m.a.empty()){bad[n]=INF;add.resize(a0);return INF;}for(auto&a:m.a){if(a.s==ACC||S.count(a.s)){best=0;ba.clear();break;}}if(best)for(auto&a:m.a){vector<int> ad=add;int c=cost(a.s,min(best-1,lim-tot),ad);if(c<best){best=c;ba.assign(ad.begin()+add.size(),ad.end());if(!c)break;}}if(best>=INF||tot+best>lim){int&b=bad[n];b=max(b,lim);add.resize(a0);return INF;}tot+=best;add.insert(add.end(),ba.begin(),ba.end());}
   return tot;};
  for(size_t h=0;h<qu.size();h++){int n=qu[h];ensureFull(n);vector<Mv> mv=cur(n)->mv;for(size_t i=0;i<mv.size();i++){auto&m=mv[i];bool z=false;for(auto&a:m.a)if(a.s==ACC||S.count(a.s))z=true;if(z)continue;int best=INF;vector<int> ba;for(int lim=1;lim<=LM&&best>=INF;lim=lim<4?lim+1:lim*2){work=0;for(auto&a:m.a){vector<int> ad;int c=cost(a.s,min(lim,best-1),ad);if(c<best){best=c;ba=ad;}}}
    if(best<INF){for(int x:ba)if(S.insert(x).second)qu.push_back(x);bad.clear();continue;}/* too long: the answer known to be safe */cur(n)->mv[i].fail.reset();if(!advance_(n,i)){cur(n)->mv[i].fail.reset();BUD=200000;bool g=advance_(n,i);BUD=20000;if(!g){BUD=bs;return false;}}{int s=cur(n)->mv[i].a[0].s;if(s!=ACC&&S.insert(s).second)qu.push_back(s);bad.clear();}}}
  out.assign(qu.begin(),qu.end());BUD=bs;return true;};
 auto dump=[&](const char*f,const vector<int>&cs){ofstream o(f);for(int i:cs){Pt k=un(V[i].p.k);auto nm=[&](int a)->string{if(a==0)return "-";if(a==1)return "A";if(a>=1000){Pt z=un(a-1000);return "("+to_string(z.first)+","+to_string(z.second)+")";}Pt e=un(L[a-2].first);int D=L[a-2].second;return D==1?"R"+to_string(e.second):D==-1?"L"+to_string(e.second):D==N?"U"+to_string(e.first):"D"+to_string(e.first);};o<<i<<" root "<<V[i].root<<" t "<<(int)V[i].p.t<<" K("<<k.first<<","<<k.second<<") "<<nm(V[i].p.a)<<" "<<nm(V[i].p.b)<<" d:";for(auto&x:V[i].d){Pt z=un(x.first);o<<" ("<<z.first<<","<<z.second<<")"<<(int)x.second;}o<<" ->\n";}};
 // CUT=secs: forbid the white checks with the most positions behind them, one by one, as long as the whole set gets smaller
 if(getenv("CUT")&&res==10&&!leaksN&&n>4){double end=now()-t0+atof(getenv("CUT")),tl=getenv("TRY")?atof(getenv("TRY")):15;vector<u8> cu(B0,B0+NN);
  auto stay=[&]{for(int q:near)for(int c=0;c<NT;c++)sol->phase(cu[q]==CC[c]?wv[q][c]:-wv[q][c]);};
  auto reach=[&](vector<int> st,set<int>&S){while(st.size()){int x=st.back();st.pop_back();Ex*e=cur(x);for(auto&m:e->mv)if(m.hint&&m.a.size()&&m.a[0].s>=0&&S.insert(m.a[0].s).second)st.push_back(m.a[0].s);}};
  struct It{int size;int node,sn;M m;};set<string> tried;vector<int> acc;
  vector<int> lastS;auto total=[&]{set<int> S;vector<int> st;for(auto&r:R)st.push_back(r.nd);reach(st,S);for(auto&r:R)S.insert(r.nd);lastS.assign(S.begin(),S.end());return (int)S.size();};
  dl=min(end,now()-t0+60);as.clear();for(int q:near)for(int c=0;c<NT;c++)if(cu[q]==CC[c])as.push_back(wv[q][c]);stay();run();int best=total();if(LG)printf("cut start %d positions res %d leaks %d\n",best,res,leaksN);
  auto ent=[&](int sn,const M&m){for(size_t z=0;z<D2[sn].en.size();z++){auto&y=D2[sn].en[z];if(y.q==m.q&&y.f==m.f&&y.t==m.t&&y.c==m.c)return (int)z;}encode(sn,m);return (int)D2[sn].en.size()-1;};
  bool deep=false;
  auto items=[&]{vector<It> o;set<int> dn;vector<pair<int,int>> st;for(size_t r=0;r<R.size();r++)st.push_back({R[r].nd,rt[r]});for(size_t h=0;h<st.size();h++){int nd=st[h].first,sn=st[h].second;if(!dn.insert(nd).second)continue;Ex*e=cur(nd);if(!e->ok)continue;vector<Mv> mv=e->mv;for(auto&m:mv){if(!m.hint||m.a.empty()||m.a[0].s<0)continue;string k=to_string(sn)+mvs(m.m);if(!tried.count(k)){set<int> S;S.insert(m.a[0].s);reach({m.a[0].s},S);o.push_back({(int)S.size(),(int)h,sn,m.m});}
    if(deep){set<int> S;S.insert(m.a[0].s);reach({m.a[0].s},S);if((int)S.size()<max(3,best/60))continue;int en=ent(sn,m.m),to=-1;for(auto&y:D2[sn].en[en].a)if(y.e==m.a[0].f&&y.t==m.a[0].t)to=y.to;if(to>=0)st.push_back({m.a[0].s,to});}}}
   sort(o.begin(),o.end(),[](const It&a,const It&b){return a.size>b.size;});return o;};
  int since=0,pass=0;if(res==10&&!leaksN)while(now()-t0<end){auto L2=items();if(L2.empty()||L2[0].size<(deep?2:1)){if(!deep){deep=true;continue;}if(!since||++pass>6)break;since=0;deep=false;tried.clear();continue;}auto x=L2[0];tried.insert(to_string(x.sn)+mvs(x.m));int en=ent(x.sn,x.m);auto&E=D2[x.sn].en[en];if(E.cm.empty())continue;int w=nw(false);vector<int> c{-w};for(int l:E.cm)c.push_back(-l);cl(c);
   as=acc;as.push_back(w);dl=min(end,now()-t0+tl);double z0=now();stay();Pt K=un(D2[x.sn].p.k);int sz=x.size;run();bool ok=res==10&&!leaksN;int t=ok?total():-1;if(LG)printf("cut %d%s K(%d,%d) %s: %s %d %.1fs\n",sz,deep?" deep":"",K.first,K.second,mvs(x.m).c_str(),ok?(t<best?"YES":"yes"):res==20?"no":"time",t,now()-z0),fflush(stdout);
   if(ok&&t<best){best=t;since++;acc.push_back(w);cu.assign(B0,B0+NN);save();if(getenv("DUMP"))dump(getenv("DUMP"),lastS);}else{/* back to the best walls */memcpy(B0,cu.data(),NN);dl=min(end+20,now()-t0+20);as=acc;for(int q:near)for(int c=0;c<NT;c++)if(cu[q]==CC[c])as.push_back(wv[q][c]);run();if(res!=10||leaksN){if(LG)puts("lost the way back");mkRoots();chg.clear();BUD=20000;leaksN=game(0,1<<30);BUD=bud0;}}}
  if(LG)printf("cut end %d positions\n",best);
  memcpy(B0,cu.data(),NN);res=10;leaksN=0;as.clear();}
 if(getenv("DUMP")&&!getenv("CUT")&&res==10&&!leaksN){vector<int> cs;ep++;pe++;double z0=now();dl=now()-t0+60;bool ok=minset(getenv("LM")?atoi(getenv("LM")):32,cs);printf("set of positions %s: %zu, %.1fs\n",ok?"complete":"NOT complete",cs.size(),now()-z0);if(ok)dump(getenv("DUMP"),cs);}
 bool yes=res==10&&!leaksN;
 printf("%s %s it %ld best %d last %d refutations %ld unknown %ld checks %ld symbolic %zu vars %d clauses %ld solve %.1fs game %.1fs total %.1fs\n",v[1],yes?"YES":res==20?(guess?"NO?":"NO"):"TIME",it,bestL,leaksN,nref,unk,nenc,D2.size(),nv,ncl,ts0,tg,now()-t0);
 if(n>4&&res!=20){if(!yes)memcpy(B0,bestB.data(),NN);ofstream o(v[4]);for(auto&l:hdr)o<<l<<"\n";for(int q=0;q<NN;q++){if(!inner(1,q))continue;Pt p=un(q);if(open.count(p)||fx.count(p))continue;bool ln=rowO(p.second)&&p.first>=HL&&p.first<=HR;for(auto&z:cols)if(z.first.first==p.first&&(z.first.second=='U'?p.second>=z.second:p.second<=z.second))ln=true;if(ln)continue;char c=UNC[B0[q]];if(c!=dfl(p))o<<"F "<<p.first<<" "<<p.second<<" "<<c<<"\n";}}
 return yes?0:1;
}
