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
struct Node{vector<pair<int,u8>> d;Pos p;int st=0;/*0 new 1 expanded 2 lose*/vector<vector<int>> ans;vector<int> ch;vector<pair<int,int>> deps;int root=-1;vector<M> mv;int depth=0;};
static vector<Node> V;static unordered_map<unsigned long,int> ix;static inline unsigned long mix(unsigned long x){x^=x>>31;x*=0x9E3779B97F4A7C15UL;x^=x>>29;x*=0xBF58476D1CE4E5B9UL;x^=x>>32;return x;}static inline unsigned long pk(bool tt=true){return HH^mix(((unsigned long)P.k<<40)^((unsigned long)P.a<<24)^((unsigned long)P.b<<8)^(tt?P.t:0)^0x1234567UL);}static vector<char> endKind(NN,0);// 1 exit , 2 entrance end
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
static void applyD(const vector<pair<int,u8>>&d,const Pos&p){HH=0;for(auto&x:d){HH^=Zb[B0[x.first]][x.first]^Zb[x.second][x.first];B.a[x.first]=x.second;}P=p;B.a[P.k]=6;}static void applyN(const Node&n){applyD(n.d,n.p);}static void clearN(const Node&n){for(auto&x:n.d)B.a[x.first]=B0[x.first];B.a[n.p.k]=B0[n.p.k];HH=0;}
static deque<int> Qu;static map<pair<int,int>,int> dummy;
static int getNode(const vector<pair<int,u8>>&d,int depth){unsigned long k=pk();auto it=ix.find(k);if(it!=ix.end())return it->second;int i=V.size();ix[k]=i;V.push_back({});V[i].d=d;V[i].p=P;V[i].depth=depth;return i;}
static void lose(int i){vector<int> st{i};while(st.size()){int x=st.back();st.pop_back();if(V[x].st==2)continue;V[x].st=2;for(auto&dp:V[x].deps){int p=dp.first,c=dp.second;if(V[p].st==2)continue;int&ch=V[p].ch[c];if(ch<0||V[p].ans[c][ch]!=x)continue;while(ch<(int)V[p].ans[c].size()&&V[V[p].ans[c][ch]].st==2)ch++;if(ch==(int)V[p].ans[c].size())st.push_back(p);else{int y=V[p].ans[c][ch];V[y].deps.push_back({p,c});if(V[y].st==0)Qu.push_back(y);}}}}
static vector<pair<int,u8>> curd(const vector<pair<int,u8>>&d,const Und&u,const Und&v){vector<pair<int,u8>> r;r.reserve(d.size()+4);auto ad=[&](int q){for(auto&x:r)if(x.first==q)return;u8 c=B.a[q];if(c==6)c=0;if(c!=B0[q])r.push_back({q,c});};for(auto&x:d)ad(x.first);for(int i=0;i<u.n;i++)ad(u.i[i]);for(int i=0;i<v.n;i++)ad(v.i[i]);sort(r.begin(),r.end());return r;}
static int FD=getenv("FD")?atoi(getenv("FD")):3;static unordered_map<unsigned long,char> fm;static vector<pair<int,u8>> cd0;static long fn=0;
static vector<pair<int,u8>> stk;// not used
static vector<Und*> path_;
static unsigned long fkey(int d){return pk(false)*31+d;}
static bool fin(int d);// white to move: all checks refuted within d more answers
static bool finA(int d){vector<Pt> o;answers(o);for(auto&a:o){Und v=doB(a.first,a.second);bool ok=!att()&&!endKind[P.k]&&fin(d);v.undo();if(ok)return true;}return false;}
static bool fin(int d){vector<M> mv;if(!moves(mv))return false;if(mv.empty())return true;if(d<=0||mv.size()>(size_t)8*d)return false;unsigned long k=fkey(d);auto it=fm.find(k);if(it!=fm.end())return it->second;fn++;bool r=true;for(auto&m:mv){Und u=doM(m);bool ok=finA(d-1);u.undo();if(!ok){r=false;break;}}fm[k]=r;return r;}
struct Q{char t;int i;};struct St{Pt k;int ty;Pt f,t;Q q;};struct Strand{vector<St> s;Pt e;Q X{'g',0},Y{'g',0};bool ctx=false;};static vector<Strand> G;
struct Root{vector<pair<int,u8>> d;Pos p;int ty;/*0 knight 1/2 queen 3 none*/int f,t,slot;int nx;string name;};static vector<Root> R;static unordered_map<unsigned long,int> RK;static int NLIM=getenv("NLIM")?atoi(getenv("NLIM")):80;static bool VV=false;
static string mvs(const M&m){char b[80];Pt a=un(m.f),c=un(m.t>=0?m.t:0);if(m.q)if(m.t>=0)sprintf(b,"Q%d>(%d,%d)",m.q,c.first,c.second);else sprintf(b,"Q%d>line%d",m.q,-m.t);else sprintf(b,"(%d,%d)-(%d,%d)%c",a.first,a.second,c.first,c.second,m.c==10?'N':'P');return b;}
// number of checks of root r that have no answer
static vector<vector<pair<int,u8>>> tmpd;
struct Res{int leak=0;bool cap=false;string msg;};
static int solveRoot(int r){V.clear();ix.clear();fm.clear();Qu.clear();V.push_back({});V[0].st=1;const Root&o=R[r];V.push_back({});V[1].d=o.d;V[1].p=o.p;V[1].root=r;int leaks=0;
 // expand the root by hand: every check is counted
 applyN(V[1]);vector<M> mv;if(!moves(mv)){clearN(V[1]);return 5;}
 vector<vector<int>> A(mv.size());
 auto collect=[&](const vector<pair<int,u8>>&d,vector<pair<int,int>>&r2,const Und&u,int dep)->bool{vector<Pt> os;answers(os);for(auto&a:os){Und v=doB(a.first,a.second);if(!att()){auto nd=curd(d,u,v);if(P.a==0||P.b==0)P.t&=2;if(P.a>P.b)swap(P.a,P.b);
   if(endKind[P.k]==1){if(endVal(nd)){v.undo();r2.clear();r2.push_back({-3000,0});return true;}}
   else{unsigned long k=pk();if(RK.count(k)){v.undo();r2.clear();r2.push_back({-3000,0});return true;}
    auto it=ix.find(k);int sc;if(it!=ix.end())sc=-500+(int)nd.size();else{bool fi=false;for(int e=0;e<=FD&&!fi;e++)fi=fin(e);if(fi){v.undo();r2.clear();r2.push_back({-2000,0});return true;}sc=cntChecks()*10+nd.size();}
    if(sc<10000){int n=getNode(nd,dep+1);if(V[n].st!=2)r2.push_back({sc,n});}}}v.undo();}sort(r2.begin(),r2.end());return !r2.empty();};
 for(size_t c=0;c<mv.size();c++){Und u=doM(mv[c]);vector<pair<int,int>> r2;auto d=V[1].d;bool ok=collect(d,r2,u,0);u.undo();for(auto&x:r2)A[c].push_back(x.second);if(!ok){}}
 {auto cp=V[1];clearN(cp);}
 V[1].ans=A;V[1].mv=mv;V[1].st=1;V[1].ch.assign(mv.size(),0);
 vector<char> dead(mv.size(),0);
 function<void(int)> loseX=[&](int i){vector<int> st{i};while(st.size()){int x=st.back();st.pop_back();if(V[x].st==2)continue;V[x].st=2;for(size_t z=0;z<V[x].deps.size();z++){auto dp=V[x].deps[z];int p=dp.first,c=dp.second;if(V[p].st==2)continue;int&ch=V[p].ch[c];if(ch<0||ch>=(int)V[p].ans[c].size()||V[p].ans[c][ch]!=x)continue;while(ch<(int)V[p].ans[c].size()&&V[V[p].ans[c][ch]].st==2)ch++;if(ch==(int)V[p].ans[c].size()){if(p==1)dead[c]=1;else st.push_back(p);}else{int y=V[p].ans[c][ch];V[y].deps.push_back({p,c});if(V[y].st==0)Qu.push_back(y);}}}};
 for(size_t c=0;c<A.size();c++){if(A[c].empty()){dead[c]=1;continue;}int y=A[c][0];if(!y)continue;V[y].deps.push_back({1,(int)c});if(V[y].st==0)Qu.push_back(y);}
 while(!Qu.empty()&&(int)V.size()<NLIM){int i=Qu.front();Qu.pop_front();if(V[i].st)continue;
  applyN(V[i]);vector<M> m2;bool ok=moves(m2);auto d=V[i].d;int dep=V[i].depth;vector<vector<int>> A2;if(ok)for(auto&m:m2){Und u=doM(m);vector<pair<int,int>> r2;bool g=collect(d,r2,u,dep);u.undo();vector<int> z;for(auto&x:r2)z.push_back(x.second);A2.push_back(z);if(!g){ok=false;break;}}
  {Pos kp=V[i].p;for(auto&x:d)B.a[x.first]=B0[x.first];B.a[kp.k]=B0[kp.k];HH=0;}
  if(!ok){V[i].ch.assign(A2.size(),-1);V[i].ans=A2;loseX(i);continue;}
  V[i].ans=A2;V[i].mv=m2;V[i].ch.assign(A2.size(),0);V[i].st=1;bool ls=false;for(size_t c=0;c<A2.size()&&!ls;c++){int&ch=V[i].ch[c];while(ch<(int)A2[c].size()&&V[A2[c][ch]].st==2)ch++;if(ch==(int)A2[c].size()){ls=true;break;}int y=A2[c][ch];if(!y)continue;V[y].deps.push_back({i,(int)c});if(V[y].st==0)Qu.push_back(y);}
  if(ls)loseX(i);}
 bool open=false;while(!Qu.empty()){int i=Qu.front();Qu.pop_front();if(V[i].st==0)open=true;}
 for(size_t c=0;c<mv.size();c++)if(dead[c]){leaks++;if(VV)printf("  %s: leak %s\n",o.name.c_str(),mvs(mv[c]).c_str());}
 if(!leaks&&open){// undecided: count the checks whose chosen node is still being explored
  leaks=1;if(VV)printf("  %s: undecided\n",o.name.c_str());}
 return leaks;}
static int EXC=3;static int CW=getenv("CW")?atoi(getenv("CW")):4;
static int evalRoot(int r){const Root&o=R[r];int bad=0;{applyD(o.d,o.p);if(att()){bad+=20;if(VV)printf("  %s: in check\n",o.name.c_str());}
  if(o.ty!=3){Und u;u.p=P;if(!o.ty){u.set(o.f,0);u.set(o.t,10);}else{int&q=o.ty==1?P.a:P.b;q=o.slot;}if(!att()){bad+=20;if(VV)printf("  %s: no check\n",o.name.c_str());}vector<Pt> a;answers(a);bool got=false;for(auto&z:a){Und v=doB(z.first,z.second);bool leg=!att();v.undo();if(!leg)continue;if(z.first==o.p.k&&z.second==o.nx){got=true;continue;}bad+=z.first==o.p.k?EXC:CW;if(VV){Pt x=un(z.first),y=un(z.second);printf("  %s: also (%d,%d)-(%d,%d)\n",o.name.c_str(),x.first,x.second,y.first,y.second);}}if(!got){bad+=20;if(VV)printf("  %s: next step illegal\n",o.name.c_str());}u.undo();}
  for(auto&x:o.d)B.a[x.first]=B0[x.first];B.a[o.p.k]=0;HH=0;}
 return bad+solveRoot(r);}
static set<int> kingSq;static int lineLo,lineHi;
static int evalLines(){int bad=0;for(auto&l:L)for(int q=l.first-l.second;inner(1,q);q-=l.second){if(B0[q])break;if(!inner(3,q))continue;Pt x=un(q);if(l.second==1||l.second==-1){if(x.first<lineLo||x.first>lineHi)continue;}bool en=false;for(int z=0;z<8;z++){int e=walk(DIRS[z],q);while(B[e]==10)e=walk(DIRS[z],e);u8 c=B[e];if(c==5||(z<4&&c==4)||(z>=4&&c==3))en=true;}for(int D:HOPS)if(B[q+D]==2)en=true;if(B[q+N]==1)en=true;if(en){/* tame: the king's own squares on the line count as well, white knights do not shut anybody in */bad+=3;if(VV)printf("  line square (%d,%d) can be entered\n",x.first,x.second);}}return bad;}
struct SC{int cost=-1;bitset<NN> bs;};static vector<SC> sc;static vector<pair<int,SC>> pend;
static int evalAll(const vector<int>&ch,bool all,int limit){pend.clear();int tot=0;vector<int> dirty;for(size_t r=0;r<sc.size();r++){bool d=all||sc[r].cost<0;if(!d)for(int q:ch)if(sc[r].bs[q]){d=true;break;}if(d)dirty.push_back(r);else tot+=sc[r].cost;}if(!all)stable_sort(dirty.begin(),dirty.end(),[&](int a,int b){return sc[a].cost>sc[b].cost;});
 for(int r:dirty){if(tot>limit)return tot;cst++;nrl=0;SC n;n.cost=r==(int)R.size()?evalLines():evalRoot(r);for(int i=0;i<nrl;i++)n.bs[rl[i]]=1;tot+=n.cost;pend.push_back({r,n});}return tot;}
static void commit(){for(auto&p:pend)sc[p.first]=p.second;}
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
 auto addR=[&](Root r){if(r.p.a>r.p.b){swap(r.p.a,r.p.b);if(r.ty==1||r.ty==2)r.ty=3-r.ty;}Pos svp=P;HH=0;for(auto&x:r.d)HH^=Zb[B0[x.first]][x.first]^Zb[x.second][x.first];P=r.p;unsigned long k=pk();P=svp;HH=0;/* a fork has two planned steps from one position, both must be tested */static set<array<unsigned long,3>> RS;if(!RS.insert({k,(unsigned long)(r.ty==0?r.f:r.ty),(unsigned long)(r.ty==0?r.t:0)}).second)return;if(!RK.count(k))RK[k]=R.size();R.push_back(r);};
 for(size_t a=0;a<G.size();a++){auto&g=G[a];if(g.ctx)continue;P={0,slot(g.X),slot(g.Y),0};bool wrong=LO&&P.a!=LO&&P.b!=LO;if(wrong)P.t=2;bool post=false;map<int,u8> d;for(size_t k=0;k<g.s.size();k++){auto&s=g.s[k];if(s.ty==3)break;P.k=id(s.k);if(endKind[P.k]||(wrong&&post))break;Root r;for(auto&x:d)r.d.push_back(x);r.p=P;r.ty=wrong?3:s.ty;r.f=id(s.f);r.t=id(s.t);r.nx=id(k+1<g.s.size()?g.s[k+1].k:g.e);char b[80];sprintf(b,"s%zu k%zu K(%d,%d)%s",a,k,s.k.first,s.k.second,wrong?" unguarded":"");r.name=b;if(s.ty==1||s.ty==2)r.slot=slot(s.q);addR(r);
   if(s.ty==0){auto put=[&](int q,u8 c){if(c==B0[q])d.erase(q);else d[q]=c;};put(r.f,0);put(r.t,10);}else{(s.ty==1?P.a:P.b)=r.slot;post=true;}}}
 if(!getenv("NOX")&&STRICT!=2){auto base=R;for(auto&r:base)if(!(r.p.t&2)&&r.p.a&&r.p.b)for(int w=0;w<2;w++){Root q=r;q.ty=3;(w?q.p.b:q.p.a)=0;q.name+=w?" only a":" only b";if(LO){bool post=r.p.a==stepPost||r.p.b==stepPost;int al=w?q.p.a:q.p.b;if(!post&&al!=LO)continue;}addR(q);}}
 if(LO&&!getenv("NOX")){// entered without the guard, all the way to the step
  auto base=R;Pos z;for(auto&r:base)if(!(r.p.t&2)&&(r.p.a==LO||r.p.b==LO)&&(r.p.a==stepPre||r.p.b==stepPre)){for(int w=0;w<3;w++){if(getenv("NOX3")&&w)continue;Root q=r;q.ty=3;q.p.a=w==2?LO:1;q.p.b=w==0?1:0;q.p.t=w==2?0:2;q.name+=w==0?" unguarded":w==1?" unguarded, one queen":" one queen";addR(q);}}}
 int x0b=99,x1b=-99,yl=99,yh=-99;for(auto&p:open){x0b=min(x0b,p.first);x1b=max(x1b,p.first);yl=min(yl,p.second);yh=max(yh,p.second);}lineLo=x0b-6;lineHi=x1b+6;
 auto fixedOpen=[&](Pt q){if(q.first<bx[0]||q.first>bx[2]||q.second<bx[1]||q.second>bx[3])return true;if(open.count(q)||fx.count(q))return true;if(rowO(q.second)&&q.first>=HL&&q.first<=HR)return true;for(auto&z:cols)if(z.first.first==q.first&&(z.first.second=='U'?q.second>=z.second:q.second<=z.second))return true;return false;};
 set<Pt> ns;for(auto&p:open)for(int dx=-3;dx<=3;dx++)for(int dy=-3;dy<=3;dy++){Pt q{p.first+dx,p.second+dy};if(!fixedOpen(q))ns.insert(q);}vector<int> near;for(auto&p:ns)near.push_back(id(p));
 sc.resize(R.size()+1);int e=evalAll({},true,1<<30);commit();
 auto nfl=[&]{int c=0;for(int q:near)if(UNC[B0[q]]!=dfl(un(q)))c++;return c;};
 double cur=e+0.01*nfl(),best=cur;vector<u8> bb(B0,B0+NN);int beste=e;mt19937 rng(seed);struct timespec ts;auto now=[&](){clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&ts);return ts.tv_sec+1e-9*ts.tv_nsec;};double t0=now(),el=0;long it=0;const char ty[]="ppPrqnb.Nn";double CY=getenv("CY")?atof(getenv("CY")):secs;double T0=getenv("T0")?atof(getenv("T0")):0.5;int start=e;
 while(beste>0&&secs>0){el=now()-t0;if(el>secs)break;it++;double T=T0*exp(-3.0*fmod(el,CY)/CY);vector<const SC*> hot;for(auto&x:sc)if(x.cost>0)hot.push_back(&x);int m=1+rng()%2;vector<int> ch;vector<pair<int,u8>> old;for(int z=0;z<m;z++){int q=near[rng()%near.size()];if(hot.size()&&rng()%10<8){auto&h=*hot[rng()%hot.size()];for(int y=0;y<60&&!h.bs[q];y++)q=near[rng()%near.size()];}char t=ty[rng()%10];if(rng()%4==0)t=dfl(un(q));u8 c=code(t);if(B0[q]==c)continue;old.push_back({q,B0[q]});B0[q]=c;B.a[q]=c;ch.push_back(q);}if(ch.empty())continue;
  double lim=cur-T*log((rng()+1.0)/4294967297.0);int ne=evalAll(ch,false,(int)lim+1);double nc=ne+0.01*nfl();if(nc<=lim){cur=nc;commit();if(nc<best){best=nc;beste=ne;bb.assign(B0,B0+NN);}}else for(int z=(int)old.size()-1;z>=0;z--){B0[old[z].first]=old[z].second;B.a[old[z].first]=old[z].second;}}
 memcpy(B0,bb.data(),NN);memcpy(B.a,B0,NN);VV=getenv("V")!=0;NLIM*=getenv("FIN")?atoi(getenv("FIN")):10;e=evalAll({},true,1<<30);printf("%s start %d cost %d roots %zu it %ld %.1fs\n",v[1],start,e,R.size(),it,now()-t0);
 if(n>4){ofstream o(v[4]);for(auto&l:hdr)o<<l<<"\n";for(int q=0;q<NN;q++){if(!inner(1,q))continue;Pt p=un(q);if(open.count(p)||fx.count(p))continue;bool ln=rowO(p.second)&&p.first>=HL&&p.first<=HR;for(auto&z:cols)if(z.first.first==p.first&&(z.first.second=='U'?p.second>=z.second:p.second<=z.second))ln=true;if(ln)continue;char c=UNC[B0[q]];if(c!=dfl(p))o<<"F "<<p.first<<" "<<p.second<<" "<<c<<"\n";}}
}
