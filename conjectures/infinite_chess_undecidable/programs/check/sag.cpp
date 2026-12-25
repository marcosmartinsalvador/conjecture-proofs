// saf file.s : safety game on one gadget. Black is safe if he can answer every check for ever, never mated, and never
// leaves through the exit with a right looking but wrong state. Greatest fixed point, on the fly.
// env V=1 list losing roots ; NL node limit ; CAPL=x,U|D the guarded line of a cap (found from the file: a queen place U/D that is no target of a step)
#include <bits/stdc++.h>
using namespace std;typedef unsigned char u8;typedef pair<int,int> Pt;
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
struct Nd{DL d;Pos p;int root=-1;Ex mn,tr;long trid=-1;long ep=-1,pe=-1;int pn,dn;bool path=false;int st=0;/*1 queued 2 expanded 3 lost*/vector<pair<int,int>> deps;};
static deque<Nd> V;static unordered_map<unsigned long,int> ix;static long trial=0,ep=0;static vector<int> Qu,vis;static int leaks=0;static size_t qh=0;
static int node(const DL&d,const Pos&p){unsigned long k=keyOf(d,p);auto it=ix.find(k);if(it!=ix.end())return it->second;int i=V.size();ix[k]=i;V.emplace_back();V[i].d=d;V[i].p=p;return i;}
static void addReads(Bits&b){for(int i=0;i<nrl;i++){int j=nix[rl[i]];if(j>=0)b.add(j);}}
static inline bool canGo(int f,int t){u8 c=B[f],e=B[t];if(!c||c>6)return false;if(e&&e<9)return false;int df=f-t;if(c==1)return e?(df==N+1||df==N-1):df==N;if(c==2){for(int D:HOPS)if(D==df)return true;return false;}if(c==6){for(int D:DIRS)if(D==df)return true;return false;}int dx=f%N-t%N,dy=f/N-t/N;bool ort=!dx||!dy;if(!ort&&abs(dx)!=abs(dy))return false;if(c==4&&!ort)return false;if(c==3&&ort)return false;int D=(dx>0)-(dx<0)+N*((dy>0)-(dy<0));return walk(D,t)==f;}
// position after an answer (board holds it): node id, ACC, or -2 = not allowed
static int succ(const DL&d,const Und&u,const Und&v,DL&nd){if(att())return -2;nd=curd(d,u,v);if(P.a==0||P.b==0)P.t&=2;if(P.a>P.b)swap(P.a,P.b);if(endKind[P.k]==1)return endVal(nd)?ACC:-2;if(endKind[P.k])return -2;unsigned long k=keyOf(nd,P);if(RK.count(k))return ACC;return node(nd,P);}
static void fullList(const DL&d,const Und&u,Mv&m){m.full=true;m.hint=false;m.fail.reset();m.a.clear();vector<Pt> os;answers(os);for(auto&a:os){Und v=doB(a.first,a.second);DL nd;int s=succ(d,u,v,nd);if(s>-2){int c=0;if(s!=ACC)c=cntChecks();if(s==ACC)m.a.insert(m.a.begin(),An{a.first,a.second,s,c});else if(c<1000)m.a.push_back(An{a.first,a.second,s,c});}v.undo();if(s==ACC)break;}}
static void compute(int n,Ex&o){DL d=V[n].d;Pos p=V[n].p;vector<Mv>&old=V[n].trid==trial?V[n].tr.mv:V[n].mn.mv;o=Ex();o.valid=true;cst++;nrl=0;applyD(d,p);vector<M> mv;o.ok=moves(mv);if(o.ok)for(auto&m:mv){Mv z;z.m=m;for(auto&w:old)if(w.m.q==m.q&&w.m.f==m.f&&w.m.t==m.t&&w.m.c==m.c){if(w.hint&&w.a.size()){An a=w.a[0];Und u=doM(m);if(canGo(a.f,a.t)){Und v=doB(a.f,a.t);DL nd;int s=succ(d,u,v,nd);v.undo();if(s>-2){z.a.push_back({a.f,a.t,s,a.c});z.hint=true;}}u.undo();}break;}o.mv.push_back(move(z));}
 for(auto&x:d)B.a[x.first]=B0[x.first];B.a[p.k]=B0[p.k];HH=0;addReads(o.b);}
static Ex*cur(int n){Nd&x=V[n];if(x.trid==trial)return &x.tr;if(x.mn.valid&&!hit(x.mn.b))return &x.mn;Ex e;compute(n,e);Nd&y=V[n];if(!y.mn.valid&&!hit(e.b)){y.mn=move(e);return &y.mn;}y.tr=move(e);y.trid=trial;return &y.tr;}
static Ex*own(int n,const Bits&b){Ex*e=cur(n);Nd&y=V[n];if(e==&y.mn&&hit(b)){y.tr=y.mn;y.trid=trial;e=&y.tr;}return e;}
static void ensureFull(int n){Ex*e=cur(n);bool need=false;for(auto&m:e->mv)if(!m.full)need=true;if(!need)return;DL&d=V[n].d;Pos p=V[n].p;vector<Mv> z=e->mv;cst++;nrl=0;applyD(d,p);for(auto&m:z)if(!m.full){An h;bool hh=m.hint&&m.a.size();if(hh)h=m.a[0];Und u=doM(m.m);fullList(d,u,m);u.undo();if(hh)for(size_t j=0;j<m.a.size();j++)if(m.a[j].f==h.f&&m.a[j].t==h.t){rotate(m.a.begin(),m.a.begin()+j,m.a.begin()+j+1);m.hint=true;break;}}for(auto&x:d)B.a[x.first]=B0[x.first];B.a[p.k]=B0[p.k];HH=0;Bits b;b.clear();addReads(b);e=own(n,b);e->mv=move(z);for(int k=0;k<NW;k++)e->b.w[k]|=b.w[k];}
static inline void touch(int n){Nd&x=V[n];if(x.ep!=ep){x.ep=ep;x.st=0;x.deps.clear();}}
// ---- proof numbers: Black proves that he is safe
static const int INF=1000000;static int budget=0;static vector<int> seenN;static long pe=0;
static inline void val(const An&a,int&p,int&d){if(a.s==ACC||!a.c){p=0;d=INF;return;}Nd&x=V[a.s];if(x.ep==ep){if(x.st==3){p=INF;d=0;return;}if(x.st){p=0;d=INF;return;}}if(x.path){p=0;d=INF;return;}if(x.pe==pe){p=x.pn;d=x.dn;return;}p=a.c;d=1;}
static void front(Mv&m,int j){if(j)rotate(m.a.begin(),m.a.begin()+j,m.a.begin()+j+1);m.hint=true;m.fail.reset();}
static void dfpn(int n,int tp,int td){Nd&x=V[n];if(x.pe!=pe){budget--;x.pe=pe;ensureFull(n);seenN.push_back(n);}Ex*e=cur(n);if(!e->ok){x.pn=INF;x.dn=0;return;}x.path=true;
 while(true){long P1=0;int bi=-1,b1=INF+1,b2=INF+1,bp=0,bj=-1,bp2=INF,bd=0;for(size_t i=0;i<e->mv.size();i++){auto&A=e->mv[i].a;int mp=INF,mp2=INF,mj=-1,md=0;long ds=0;for(size_t j=0;j<A.size();j++){int p,d;val(A[j],p,d);ds+=d;if(p<mp){mp2=mp;mp=p;mj=j;md=d;}else if(p<mp2)mp2=p;if(!p)break;}int di=mp==0?INF:min<long>(ds,INF);P1+=mp;if(mp>0){if(di<b1){b2=b1;b1=di;bi=i;bp=mp;bp2=mp2;bj=mj;bd=md;}else if(di<b2)b2=di;}}
  x.pn=min<long>(P1,INF);x.dn=bi<0?INF:min(b1,INF);if(x.pn==0){for(auto&m:e->mv)for(size_t j=0;j<m.a.size();j++){int p,d;val(m.a[j],p,d);if(!p){front(m,j);break;}}break;}
  if(x.dn==0||x.pn>=tp||x.dn>=td||budget<0||bj<0)break;
  int s=e->mv[bi].a[bj].s;int t1=min<long>((long)tp-(x.pn-bp),(long)bp2+1),t2=min(td,b2+1)-b1+bd;{int b0=budget;dfpn(s,t1,t2);e=cur(n);if(budget==b0)budget--;}}
 x.path=false;}
static int BUD=getenv("BUD")?atoi(getenv("BUD")):15;static long npn=0,npf=0;
static bool pnMv(int n,int i){ensureFull(n);Ex*e=cur(n);npn++;pe++;budget=BUD;seenN.clear();V[n].path=true;bool ok=false;while(true){auto&A=e->mv[i].a;int bp=INF+1,b2=INF,bj=-1;for(size_t j=0;j<A.size();j++){int p,d;val(A[j],p,d);if(p<bp){b2=min(bp,INF);bp=p;bj=j;}else if(p<b2)b2=p;}if(bj<0||bp>=INF)break;if(!bp){front(e->mv[i],bj);ok=true;break;}if(budget<0)break;{int b0=budget;dfpn(A[bj].s,b2+1,INF);e=cur(n);if(budget==b0)budget--;}}V[n].path=false;
 if(!ok){npf++;auto fb=make_shared<Bits>();fb->clear();for(int x:seenN){Ex*z=cur(x);for(int k=0;k<NW;k++)fb->w[k]|=z->b.w[k];}e=own(n,*fb);e->mv[i].fail=fb;e->mv[i].hint=false;}return ok;}
static bool advance_(int n,int i){for(int z=0;z<4;z++){Ex*e=cur(n);Mv&m=e->mv[i];if(m.hint&&m.a.size()){int s=m.a[0].s;if(s==ACC)return true;touch(s);Nd&y=V[s];if(y.st!=3){y.deps.push_back({n,i});if(!y.st){y.st=1;Qu.push_back(s);}return true;}}else if(m.fail&&!hit(*m.fail))return false;if(!pnMv(n,i))return false;}return false;}
static void loseN(int n){vector<int> st{n};while(st.size()){int x=st.back();st.pop_back();if(V[x].st==3)continue;V[x].st=3;auto dp=move(V[x].deps);V[x].deps.clear();for(auto&q:dp){int p=q.first,c=q.second;if(V[p].st==3)continue;Mv&m=cur(p)->mv[c];if(!m.hint||m.a.empty()||m.a[0].s!=x)continue;if(!advance_(p,c)){if(V[p].root>=0)leaks++;else st.push_back(p);}}}}
static void expand(int n){Ex*e=cur(n);vis.push_back(n);V[n].st=2;if(!e->ok){if(V[n].root>=0)leaks+=5;else loseN(n);return;}int k=e->mv.size();for(int i=0;i<k;i++)if(!advance_(n,i)){if(V[n].root>=0)leaks++;else{loseN(n);return;}}}
static vector<int> ord;
// the whole game: number of checks without a (found) answer
static int game(int base,int limit){ep++;vis.clear();leaks=0;Qu.clear();qh=0;for(int r:ord){int n=R[r].nd;touch(n);expand(n);while(qh<Qu.size()){int x=Qu[qh++];if(V[x].st!=1)continue;expand(x);if(base+leaks>limit)return base+leaks;}Qu.clear();qh=0;if(base+leaks>limit)return base+leaks;}return base+leaks;}
static void commitG(){for(auto&x:V){if(x.trid==trial){x.mn=move(x.tr);x.trid=-1;}else if(x.mn.valid){if(hit(x.mn.b))x.mn.valid=false;else for(auto&m:x.mn.mv)if(m.fail&&hit(*m.fail))m.fail.reset();}}}
static int EXC=3;static int CW=getenv("CW")?atoi(getenv("CW")):4;
static int evalRoot(int r){const Root&o=R[r];int bad=0;{applyD(o.d,o.p);if(att()){bad+=20;if(VV)printf("  %s: in check\n",o.name.c_str());}
  if(o.ty!=3){Und u;u.p=P;if(!o.ty){u.set(o.f,0);u.set(o.t,10);}else{int&q=o.ty==1?P.a:P.b;q=o.slot;}if(!att()){bad+=20;if(VV)printf("  %s: no check\n",o.name.c_str());}vector<Pt> a;answers(a);bool got=false;for(auto&z:a){Und v=doB(z.first,z.second);bool leg=!att();v.undo();if(!leg)continue;if(z.first==o.p.k&&z.second==o.nx){got=true;continue;}bad+=z.first==o.p.k?EXC:CW;if(VV){Pt x=un(z.first),y=un(z.second);printf("  %s: also (%d,%d)-(%d,%d)\n",o.name.c_str(),x.first,x.second,y.first,y.second);}}if(!got){bad+=20;if(VV)printf("  %s: next step illegal\n",o.name.c_str());}u.undo();}
  for(auto&x:o.d)B.a[x.first]=B0[x.first];B.a[o.p.k]=0;HH=0;}
 return bad;}
static set<int> kingSq;static int lineLo,lineHi;
static int evalLines(){int bad=0;for(auto&l:L)for(int q=l.first-l.second;inner(1,q);q-=l.second){if(B0[q])break;if(!inner(3,q))continue;Pt x=un(q);if(l.second==1||l.second==-1){if(x.first<lineLo||x.first>lineHi)continue;}bool en=false;for(int z=0;z<8;z++){int e=walk(DIRS[z],q);while(B[e]==10)e=walk(DIRS[z],e);u8 c=B[e];if(c==5||(z<4&&c==4)||(z>=4&&c==3))en=true;}for(int D:HOPS)if(B[q+D]==2)en=true;if(B[q+N]==1)en=true;if(en){/* tame: the king's own squares on the line count as well, white knights do not shut anybody in */bad+=3;if(VV)printf("  line square (%d,%d) can be entered\n",x.first,x.second);}}return bad;}
struct SC{int cost=-1;Bits b;};static vector<SC> sc;static vector<pair<int,SC>> pend;static vector<int> lastL;
static int evalAll(const vector<int>&ch,bool all,int limit){pend.clear();trial++;chg.clear();for(int q:ch)chg.push_back(nix[q]);int tot=0;vector<int> dirty;for(size_t r=0;r<sc.size();r++){bool d=all||sc[r].cost<0||hit(sc[r].b);if(d)dirty.push_back(r);else tot+=sc[r].cost;}
 for(int r:dirty){if(tot>limit)return tot;cst++;nrl=0;SC n;n.cost=r==(int)R.size()?evalLines():evalRoot(r);n.b.clear();addReads(n.b);tot+=n.cost;pend.push_back({r,n});}if(tot>limit)return tot;return game(tot,limit);}
static vector<int> hotp;static vector<Bits> hotf;static mt19937 rng;
static void mkRoots(){V.clear();ix.clear();for(size_t r=0;r<R.size();r++){R[r].nd=node(R[r].d,R[r].p);V[R[r].nd].root=r;}}
static vector<string> leakMsg;
static void commit(){for(auto&p:pend)sc[p.first]=p.second;
 // where does it leak ?
 hotp.clear();hotf.clear();leakMsg.clear();vector<int> bad;for(size_t r=0;r<sc.size();r++)if(sc[r].cost>0)for(int z=0;z<8;z++)hotp.push_back(-1-(int)r);
 for(size_t r=0;r<R.size();r++){int x=R[r].nd;Ex*e=cur(x);for(auto&m:e->mv)if(!m.hint){if(VV)leakMsg.push_back(R[r].name+": leak "+mvs(m.m));for(int w=0;w<3;w++)hotp.push_back(x);if(m.fail)for(int w=0;w<9;w++){hotf.push_back(*m.fail);}}}
 // roots with trouble first next time
 ord.clear();{vector<char> b(R.size(),0);for(int h:hotp)if(h>=0&&V[h].root>=0)b[V[h].root]=1;for(size_t r=0;r<R.size();r++)if(b[r])ord.push_back(r);for(size_t r=0;r<R.size();r++)if(!b[r])ord.push_back(r);}
 commitG();if(V.size()>80000){mkRoots();hotp.clear();}}
int main(int n,char**v){{mt19937_64 zr(77);for(int c=0;c<16;c++)for(int i=0;i<NN;i++)Zb[c][i]=(c==0||c==6||c==13)?0:zr();}ifstream f(v[1]);double secs=n>2?atof(v[2]):0;int seed=n>3?atoi(v[3]):1;string t;map<Pt,char> fl,fx;vector<int> TR,SR;int HL=-999,HR=999;int bx[4]={-99,-99,99,99};map<pair<int,char>,int> cols;vector<string> hdr;auto addc=[&](Q q,int y){if(q.t!='U'&&q.t!='D')return;auto it=cols.find({q.i,q.t});if(it==cols.end())cols[{q.i,q.t}]=y;else it->second=q.t=='U'?min(it->second,y):max(it->second,y);};
 {string l;ifstream g(v[1]);while(getline(g,l)){if(l.size()&&l[0]!='F')hdr.push_back(l);}}
 while(f>>t){if(t=="S"){int l;Strand s;string z;f>>l>>s.e.first>>s.e.second>>z>>s.X.t>>s.X.i>>s.Y.t>>s.Y.i;s.ctx=z=="J";for(int i=0;i<l;i++){St q;string w;f>>q.k.first>>q.k.second>>w;if(w=="N"){q.ty=0;f>>q.f.first>>q.f.second>>q.t.first>>q.t.second;}else if(w=="E")q.ty=3;else{q.ty=w=="X"?1:2;f>>q.q.t>>q.q.i;addc(q.q,q.k.second);}s.s.push_back(q);}G.push_back(s);}
  else if(t=="F"||t=="Z"){int x,y;char q;f>>x>>y>>q;(t=="F"?fl:fx)[{x,y}]=q;}else if(t=="O"){int x,y;f>>x>>y;fx[{x,y}]='.';}else if(t=="C"){Q q;int st;f>>q.t>>q.i>>st;addc(q,st);}else if(t=="ROWS"){int m,q;f>>m;while(m--){f>>q;TR.push_back(q);}f>>m;while(m--){f>>q;SR.push_back(q);}}else if(t=="HALF")f>>HL>>HR;else if(t=="BOX"){for(int i=0;i<4;i++)f>>bx[i];}}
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
 {set<Pt> en;for(auto&g:G)if(!g.ctx)en.insert(g.e);for(auto&g:G)if(g.ctx&&en.count(g.s[0].k))for(auto&q:g.s)endKind[id(q.k)]=1;}// every way out: a fork has two
 auto addR=[&](Root r){if(r.p.a>r.p.b){swap(r.p.a,r.p.b);if(r.ty==1||r.ty==2)r.ty=3-r.ty;}unsigned long k=keyOf(r.d,r.p);/* a fork has two planned steps from one position, both must be tested */static set<array<unsigned long,3>> RS;if(!RS.insert({k,(unsigned long)(r.ty==0?r.f:r.ty),(unsigned long)(r.ty==0?r.t:0)}).second)return;RK.insert(k);R.push_back(r);};
 for(size_t a=0;a<G.size();a++){auto&g=G[a];if(g.ctx)continue;P={0,slot(g.X),slot(g.Y),0};bool wrong=LO&&P.a!=LO&&P.b!=LO;if(wrong)P.t=2;bool post=false;map<int,u8> d;for(size_t k=0;k<g.s.size();k++){auto&s=g.s[k];if(s.ty==3)break;P.k=id(s.k);if(endKind[P.k]||(wrong&&post))break;Root r;for(auto&x:d)r.d.push_back(x);r.p=P;r.ty=wrong?3:s.ty;r.f=id(s.f);r.t=id(s.t);r.nx=id(k+1<g.s.size()?g.s[k+1].k:g.e);char b[80];sprintf(b,"s%zu k%zu K(%d,%d)%s",a,k,s.k.first,s.k.second,wrong?" unguarded":"");r.name=b;if(s.ty==1||s.ty==2)r.slot=slot(s.q);addR(r);
   if(s.ty==0){auto put=[&](int q,u8 c){if(c==B0[q])d.erase(q);else d[q]=c;};put(r.f,0);put(r.t,10);}else{(s.ty==1?P.a:P.b)=r.slot;post=true;}}}
 if(!getenv("NOX")&&STRICT!=2){auto base=R;for(auto&r:base)if(!(r.p.t&2)&&r.p.a&&r.p.b)for(int w=0;w<2;w++){Root q=r;q.ty=3;(w?q.p.b:q.p.a)=0;q.name+=w?" only a":" only b";if(LO){bool post=r.p.a==stepPost||r.p.b==stepPost;int al=w?q.p.a:q.p.b;if(!post&&al!=LO)continue;}addR(q);}}
 if(LO&&!getenv("NOX")){// entered without the guard, all the way to the step
  auto base=R;Pos z;for(auto&r:base)if(!(r.p.t&2)&&(r.p.a==LO||r.p.b==LO)&&(r.p.a==stepPre||r.p.b==stepPre)){for(int w=0;w<3;w++){if(getenv("NOX3")&&w)continue;Root q=r;q.ty=3;q.p.a=w==2?LO:1;q.p.b=w==0?1:0;q.p.t=w==2?0:2;q.name+=w==0?" unguarded":w==1?" unguarded, one queen":" one queen";addR(q);}}}
 int x0b=99,x1b=-99,yl=99,yh=-99;for(auto&p:open){x0b=min(x0b,p.first);x1b=max(x1b,p.first);yl=min(yl,p.second);yh=max(yh,p.second);}lineLo=x0b-6;lineHi=x1b+6;
 auto fixedOpen=[&](Pt q){if(q.first<bx[0]||q.first>bx[2]||q.second<bx[1]||q.second>bx[3])return true;if(open.count(q)||fx.count(q))return true;if(rowO(q.second)&&q.first>=HL&&q.first<=HR)return true;for(auto&z:cols)if(z.first.first==q.first&&(z.first.second=='U'?q.second>=z.second:q.second<=z.second))return true;return false;};
 set<Pt> ns;for(auto&p:open)for(int dx=-3;dx<=3;dx++)for(int dy=-3;dy<=3;dy++){Pt q{p.first+dx,p.second+dy};if(!fixedOpen(q))ns.insert(q);}vector<int> near;for(auto&p:ns)near.push_back(id(p));
 if(near.size()>NW*64){cerr<<"near "<<near.size()<<"\n";return 1;}for(size_t i=0;i<near.size();i++)nix[near[i]]=i;rng.seed(seed);sc.resize(R.size()+1);mkRoots();for(size_t r=0;r<R.size();r++)ord.push_back(r);if(secs<=0)VV=true;int e=evalAll({},true,1<<30);commit();if(secs<=0){for(auto&l:leakMsg)puts(l.c_str());}
 auto nfl=[&]{int c=0;for(int q:near)if(UNC[B0[q]]!=dfl(un(q)))c++;return c;};
 double cur=e+0.01*nfl(),best=cur;vector<u8> bb(B0,B0+NN);int beste=e;struct timespec ts;auto now=[&](){clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&ts);return ts.tv_sec+1e-9*ts.tv_nsec;};double t0=now(),el=0;long it=0;const char ty[]="ppPrqnb.Nn";double CY=getenv("CY")?atof(getenv("CY")):secs;double T0=getenv("T0")?atof(getenv("T0")):0.5;int start=e,GIVE=getenv("GIVE")?atoi(getenv("GIVE")):1<<30;
 while(beste>0&&secs>0){el=now()-t0;if(el>secs||(el>0.3*secs&&beste>GIVE))break;it++;double T=T0*exp(-3.0*fmod(el,CY)/CY);int m=1+rng()%2;vector<int> ch;vector<pair<int,u8>> old;for(int z=0;z<m;z++){int q=near[rng()%near.size()];if(hotp.size()&&rng()%10<8){int h=rng()%(hotp.size()+hotf.size());bool hf=h>=(int)hotp.size();int hi=h;if(!hf)h=hotp[h];const Bits&hb=hf?hotf[hi-hotp.size()]:h<0?sc[-1-h].b:V[h].mn.b;for(int y=0;y<60&&!hb.has(nix[q]);y++)q=near[rng()%near.size()];}char t=ty[rng()%10];if(rng()%4==0)t=dfl(un(q));u8 c=code(t);if(B0[q]==c)continue;old.push_back({q,B0[q]});B0[q]=c;B.a[q]=c;ch.push_back(q);}if(ch.empty())continue;
  double lim=cur-T*log((rng()+1.0)/4294967297.0);int ne=evalAll(ch,false,(int)lim+1);double nc=ne+0.01*nfl();if(nc<=lim){cur=nc;commit();if(nc<best){best=nc;beste=ne;bb.assign(B0,B0+NN);}}else for(int z=(int)old.size()-1;z>=0;z--){B0[old[z].first]=old[z].second;B.a[old[z].first]=old[z].second;}}
 memcpy(B0,bb.data(),NN);memcpy(B.a,B0,NN);VV=true;BUD=max(BUD*10,400);mkRoots();for(auto&x:sc)x.cost=-1;e=evalAll({},true,1<<30);leakMsg.clear();commit();if(getenv("V"))for(auto&l:leakMsg)puts(l.c_str());printf("%s start %d cost %d roots %zu it %ld %.1fs nodes %zu pn %ld fail %ld\n",v[1],start,e,R.size(),it,now()-t0,V.size(),npn,npf);
 if(n>4){ofstream o(v[4]);for(auto&l:hdr)o<<l<<"\n";for(int q=0;q<NN;q++){if(!inner(1,q))continue;Pt p=un(q);if(open.count(p)||fx.count(p))continue;bool ln=rowO(p.second)&&p.first>=HL&&p.first<=HR;for(auto&z:cols)if(z.first.first==p.first&&(z.first.second=='U'?p.second>=z.second:p.second<=z.second))ln=true;if(ln)continue;char c=UNC[B0[q]];if(c!=dfl(p))o<<"F "<<p.first<<" "<<p.second<<" "<<c<<"\n";}}
}
