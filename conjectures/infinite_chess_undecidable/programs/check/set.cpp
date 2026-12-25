// saf file.s : safety game on one gadget. Black is safe if he can answer every check for ever, never mated, and never
// leaves through the exit with a right looking but wrong state. Greatest fixed point, on the fly.
// env V=1 list losing roots ; NL node limit ; CAPL=x,U|D the guarded line of a cap (found from the file: a queen place U/D that is no target of a step)
#include <bits/stdc++.h>
using namespace std;typedef unsigned char u8;typedef pair<int,int> Pt;
static const int N=96,H0=48,NN=N*N;static u8 B0[NN],B[NN];
static const int DIRS[8]={1,-1,N,-N,N+1,-N-1,N-1,-N+1};static const int HOPS[8]={2*N+1,-2*N-1,2*N-1,-2*N+1,N+2,-N-2,N-2,-N+2};static const int LOW[2]={-N-1,-N+1},HIGH[2]={N+1,N-1};
static inline bool inner(int m,int i){int x=i%N,y=i/N;return i>=0&&i<NN&&x>=m&&x+m<N&&y>=m&&y+m<N;}
static inline int id(Pt p){return (p.second+H0)*N+p.first+H0;}static inline Pt un(int i){return {i%N-H0,i/N-H0};}
static vector<pair<int,int>> L;static int lineOf(int j,int D){for(size_t i=0;i<L.size();i++)if(L[i].first==j&&L[i].second==D)return i+2;return 0;}
struct Pos{int k,a,b;u8 t;};static Pos P;// t: 0 genuine 1 tainted ; +2 = entered without the guard
static inline int walk(int D,int i){do i+=D;while(!B[i]);return i;}
static bool seen(int D,int i){int e=walk(D,i);if(B[e]==13)return true;if(B[e]!=8)return false;int l=lineOf(e,D);return l&&(l==P.a||l==P.b);}
static bool att(){int k=P.k;for(int D:DIRS)if(seen(D,k))return true;for(int D:HOPS)if(B[k+D]==10)return true;for(int D:LOW)if(B[k+D]==9)return true;return false;}
struct M{int q,f,t,c;};// q 0 piece f->t code c ; q 1/2 queen a/b: t>=0 lands on t, else slot -t
static bool comes(int t,int a){for(int D:DIRS){int e=walk(D,t);if(a>=1000?e==a-1000:(B[e]==8&&lineOf(e,D)==a&&a>1))return true;}return false;}
static bool moves(vector<M>&o){int k=P.k;if(!inner(6,k))return false;for(int D:HOPS)if(B[k+D]<8)for(int E:HOPS)if(B[k+D+E]==10)o.push_back({0,k+D+E,k+D,10});
 for(int D:LOW){int t=k+D;if(!B[t]){if(B[t-N]==9)o.push_back({0,t-N,t,9});}else if(B[t]<8)for(int E:LOW)if(B[t+E]==9)o.push_back({0,t+E,t,9});}
 auto land=[&](int t){if(P.a&&comes(t,P.a))o.push_back({1,0,t,13});if(P.b&&comes(t,P.b))o.push_back({2,0,t,13});};
 for(int D:DIRS){int i=k;while(true){int t=i+D;u8 c=B[t];if(!c){land(t);i=t;continue;}if(c<8)land(t);else if(c==8){int l=lineOf(t,D);if(l){if(P.a&&P.a!=l)o.push_back({1,0,-l,0});if(P.b&&P.b!=l)o.push_back({2,0,-l,0});}}else if(c==13);else if(seen(D,t)){if(c==10){for(int E:HOPS)if(B[t+E]<8)o.push_back({0,t,t+E,10});}else{if(!B[t+N])o.push_back({0,t,t+N,9});for(int E:HIGH)if(B[t+E]&&B[t+E]<8)o.push_back({0,t,t+E,9});}}break;}}return true;}
static int stepPre=0,stepPost=0;// slots of the planned queen step
struct Und{Pos p;int i[3];u8 c[3];int n=0;void set(int j,u8 v){i[n]=j;c[n++]=B[j];B[j]=v;}void undo(){while(n){n--;B[i[n]]=c[n];}P=p;}};
static Und doM(const M&m){Und u;u.p=P;if(!m.q){u.set(m.f,0);u.set(m.t,m.c);}else{int&s=m.q==1?P.a:P.b;int o=s;if(s>=1000)u.set(s-1000,0);if(m.t>=0){u.set(m.t,13);s=1000+m.t;}else s=-m.t;if(!(o==stepPre&&s==stepPost))P.t|=1;}return u;}
static Und doB(int f,int t){Und u;u.p=P;u8 c=B[f];u.set(f,0);u.set(t,c);if(c==6)P.k=t;if(P.a==1000+t)P.a=0;if(P.b==1000+t)P.b=0;return u;}
static void answers(vector<Pt>&o){int k=P.k;int ch=-1,nc=0;for(int D:HOPS)if(B[k+D]==10){ch=k+D;nc++;}for(int D:LOW)if(B[k+D]==9){ch=k+D;nc++;}vector<int> ray;for(int D:DIRS)if(seen(D,k)){nc++;int i=k;while(true){i+=D;if(B[i]){if(B[i]==13)ray.push_back(i);break;}ray.push_back(i);}}
 if(nc==1){if(ch>=0)ray.push_back(ch);for(int t:ray){bool cap=B[t]!=0;for(int z=0;z<8;z++){int e=walk(DIRS[z],t);u8 c=B[e];if(c==5||(z<4&&c==4)||(z>=4&&c==3))o.push_back({e,t});}for(int D:HOPS)if(B[t+D]==2)o.push_back({t+D,t});if(cap){for(int D:HIGH)if(B[t+D]==1)o.push_back({t+D,t});}else if(B[t+N]==1)o.push_back({t+N,t});}}
 for(int D:DIRS){int t=k+D;if(B[t]==0||B[t]>=9)o.push_back({k,t});}}
typedef string Key;static vector<int> diffs(){return {};}
static vector<int> touched;// squares that differ from base are searched among touched ones
static vector<char> isT(NN,0);
struct Node{vector<pair<int,u8>> d;Pos p;int st=0;/*0 new 1 expanded 2 lose*/vector<vector<int>> ans;vector<int> ch;vector<pair<int,int>> deps;int root=-1;vector<M> mv;int depth=0;};
static vector<Node> V;static unordered_map<string,int> ix;static vector<char> endKind(NN,0);// 1 exit , 2 entrance end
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
static void applyN(const Node&n){for(auto&x:n.d)B[x.first]=x.second;P=n.p;B[P.k]=6;}static void clearN(const Node&n){for(auto&x:n.d)B[x.first]=B0[x.first];B[n.p.k]=B0[n.p.k];}
static deque<int> Qu;static map<pair<int,int>,int> dummy;
static int getNode(const vector<pair<int,u8>>&d,int depth){string k=mk(d,P);auto it=ix.find(k);if(it!=ix.end())return it->second;int i=V.size();ix[k]=i;V.push_back({});V[i].d=d;V[i].p=P;V[i].depth=depth;return i;}
static void lose(int i){vector<int> st{i};while(st.size()){int x=st.back();st.pop_back();if(V[x].st==2)continue;V[x].st=2;for(auto&dp:V[x].deps){int p=dp.first,c=dp.second;if(V[p].st==2)continue;int&ch=V[p].ch[c];if(ch<0||V[p].ans[c][ch]!=x)continue;while(ch<(int)V[p].ans[c].size()&&V[V[p].ans[c][ch]].st==2)ch++;if(ch==(int)V[p].ans[c].size())st.push_back(p);else{int y=V[p].ans[c][ch];V[y].deps.push_back({p,c});if(V[y].st==0)Qu.push_back(y);}}}}
static vector<pair<int,u8>> curd(const vector<pair<int,u8>>&d,const Und&u,const Und&v){map<int,u8> m;for(auto&x:d)m[x.first]=1;for(int i=0;i<u.n;i++)m[u.i[i]]=1;for(int i=0;i<v.n;i++)m[v.i[i]]=1;vector<pair<int,u8>> r;for(auto&x:m){u8 c=B[x.first];if(c==6)c=0;if(c!=B0[x.first])r.push_back({x.first,c});}return r;}
static int FD=getenv("FD")?atoi(getenv("FD")):3;static unordered_map<string,char> fm;static vector<pair<int,u8>> cd0;static long fn=0;
static vector<pair<int,u8>> stk;// not used
static vector<Und*> path_;
static string fkey(int d){map<int,u8> m;for(auto&x:cd0)m[x.first]=1;for(auto u:path_)for(int i=0;i<u->n;i++)m[u->i[i]]=1;vector<pair<int,u8>> r;for(auto&x:m){u8 c=B[x.first];if(c==6)c=0;if(c!=B0[x.first])r.push_back({x.first,c});}Pos z=P;z.t=0;string k=mk(r,z);k.push_back(d);return k;}
static bool fin(int d);// white to move: all checks refuted within d more answers
static bool finA(int d){vector<Pt> o;answers(o);for(auto&a:o){Und v=doB(a.first,a.second);path_.push_back(&v);bool ok=!att()&&!endKind[P.k]&&fin(d);path_.pop_back();v.undo();if(ok)return true;}return false;}
static bool fin(int d){vector<M> mv;if(!moves(mv))return false;if(mv.empty())return true;if(d<=0||mv.size()>(size_t)8*d)return false;string k=fkey(d);auto it=fm.find(k);if(it!=fm.end())return it->second;fn++;bool r=true;for(auto&m:mv){Und u=doM(m);path_.push_back(&u);bool ok=finA(d-1);path_.pop_back();u.undo();if(!ok){r=false;break;}}fm[k]=r;return r;}
static void expand(int i){applyN(V[i]);vector<M> mv;bool ok=moves(mv);vector<vector<int>> A;vector<pair<int,u8>> d=V[i].d;int dep=V[i].depth;if(!ok){clearN(V[i]);lose(i);return;}
 for(auto&m:mv){Und u=doM(m);vector<Pt> o;answers(o);vector<pair<int,int>> r;for(auto&a:o){Und v=doB(a.first,a.second);if(!att()){auto nd=curd(d,u,v);if(P.a==0||P.b==0)P.t&=2;/* no taint with one queen */if(P.a==0&&P.b>0)swap(P.a,P.b);
   if(endKind[P.k]==1){if(endVal(nd))r.push_back({-1,-1});}
   else{string k=mk(nd,P);auto it=ix.find(k);int sc;if(it!=ix.end())sc=V[it->second].root>=0?-1000:-500+(int)nd.size();else{path_.clear();cd0=nd;bool fi=false;for(int e=0;e<=FD&&!fi;e++)fi=fin(e);if(fi){r.push_back({-2000,-1});v.undo();break;}sc=cntChecks()*10+nd.size();}if(sc<10000){int n=getNode(nd,dep+1);if(V[n].st!=2)r.push_back({sc,n});}}}
   v.undo();}
  sort(r.begin(),r.end());vector<int> z;bool acc=false;for(auto&x:r)if(x.second<0)acc=true;else z.push_back(x.second);if(acc)z.clear();A.push_back(z);if(acc)A.back().push_back(0);u.undo();if(A.back().empty()){clearN(V[i]);V[i].ans=A;V[i].mv=mv;V[i].st=1;lose(i);V[i].ch.assign(mv.size(),-1);return;}}
 clearN(V[i]);V[i].ans=A;V[i].mv=mv;V[i].ch.assign(A.size(),0);V[i].st=1;for(size_t c=0;c<A.size();c++){int y=A[c][0];V[y].deps.push_back({i,(int)c});if(V[y].st==0)Qu.push_back(y);else if(V[y].st==2){/*cannot happen*/}}}
struct Q{char t;int i;};struct St{Pt k;int ty;Pt f,t;Q q;};struct Strand{vector<St> s;Pt e;Q X{'g',0},Y{'g',0};bool ctx=false;};static vector<Strand> G;
int main(int n,char**v){ifstream f(v[1]);string t;map<Pt,char> fl;vector<int> TR,SR;int HL=-999,HR=999;map<pair<int,char>,int> cols;auto addc=[&](Q q,int y){if(q.t!='U'&&q.t!='D')return;auto it=cols.find({q.i,q.t});if(it==cols.end())cols[{q.i,q.t}]=y;else it->second=q.t=='U'?min(it->second,y):max(it->second,y);};
 while(f>>t){if(t=="S"){int l;Strand s;string z;f>>l>>s.e.first>>s.e.second>>z>>s.X.t>>s.X.i>>s.Y.t>>s.Y.i;s.ctx=z=="J";for(int i=0;i<l;i++){St q;string w;f>>q.k.first>>q.k.second>>w;if(w=="N"){q.ty=0;f>>q.f.first>>q.f.second>>q.t.first>>q.t.second;}else if(w=="E")q.ty=3;else{q.ty=w=="X"?1:2;f>>q.q.t>>q.q.i;addc(q.q,q.k.second);}s.s.push_back(q);}G.push_back(s);}
  else if(t=="F"||t=="Z"){int x,y;char q;f>>x>>y>>q;fl[{x,y}]=q;}else if(t=="O"){int x,y;f>>x>>y;}else if(t=="C"){Q q;int st;f>>q.t>>q.i>>st;addc(q,st);}else if(t=="ROWS"){int m,q;f>>m;while(m--){f>>q;TR.push_back(q);}f>>m;while(m--){f>>q;SR.push_back(q);}}else if(t=="HALF")f>>HL>>HR;else if(t=="BOX"){int z;for(int i=0;i<4;i++)f>>z;}}
 auto rowT=[&](int y){return count(TR.begin(),TR.end(),y)>0;};auto rowS=[&](int y){return count(SR.begin(),SR.end(),y)>0;};auto rowO=[&](int y){return rowT(y)||rowS(y);};
 auto code=[&](char c)->int{switch(c){case'.':return 0;case'p':return 1;case'n':return 2;case'b':return 3;case'r':return 4;case'q':return 5;case'P':return 9;case'N':return 10;}cerr<<"piece "<<c<<"\n";exit(1);};
 for(int i=0;i<NN;i++){Pt p=un(i);char c=rowO(p.second-1)&&!rowO(p.second)?'P':'p';auto it=fl.find(p);if(it!=fl.end())c=it->second;if(rowO(p.second)&&p.first>=HL&&p.first<=HR)c='.';for(auto&z:cols)if(z.first.first==p.first&&(z.first.second=='U'?p.second>=z.second:p.second<=z.second))c='.';B0[i]=code(c);}
 for(auto&g:G){for(auto&s:g.s){B0[id(s.k)]=0;if(!s.ty)B0[id(s.f)]=B0[id(s.t)]=0;}B0[id(g.e)]=0;}for(auto&g:G){set<Pt> se;for(auto&s:g.s)if(!s.ty){if(!se.count(s.f))B0[id(s.f)]=10;se.insert(s.f);se.insert(s.t);}}
 for(int y=-H0+1;y<N-H0-1;y++){if(rowT(y)&&HR>90)L.push_back({id({N-H0-1,y}),1});if(rowS(y)&&HL<-90)L.push_back({id({-H0,y}),-1});}for(auto&c:cols)L.push_back(c.first.second=='U'?make_pair(id({c.first.first,N-H0-1}),N):make_pair(id({c.first.first,-H0}),-N));
 for(int i=0;i<NN;i++)if(!inner(1,i))B0[i]=B0[i]?1:8;for(auto&l:L)B0[l.first]=8;memcpy(B,B0,NN);
 auto slot=[&](Q q)->int{if(q.t=='g')return 0;if(q.t=='A')return 1;for(size_t l=0;l<L.size();l++){Pt e=un(L[l].first);int D=L[l].second;if((q.t=='R'&&D==1&&e.second==q.i)||(q.t=='L'&&D==-1&&e.second==q.i)||(q.t=='U'&&D==N&&e.first==q.i)||(q.t=='D'&&D==-N&&e.first==q.i))return l+2;}return 1;};
 // main line: strands with the places of the first strand that is followed by a queen step
 int qs=-1,qk=-1;for(size_t a=0;a<G.size()&&qs<0;a++)for(size_t k=0;k<G[a].s.size();k++)if(G[a].s[k].ty==1||G[a].s[k].ty==2){qs=a;qk=k;break;}
 map<Pt,vector<int>> starts;for(size_t a=0;a<G.size();a++)if(G[a].s.size())starts[G[a].s[0].k].push_back(a);
 int xa=slot(G[qs>=0?qs:0].X),xb=slot(G[qs>=0?qs:0].Y);vector<int> chain;/* strands in walking order with right places */
 if(qs>=0){auto&s=G[qs].s[qk];Q pre=s.ty==1?G[qs].X:G[qs].Y,oth=s.ty==1?G[qs].Y:G[qs].X;stepPre=slot(pre);stepPost=slot(s.q);int o=slot(oth);outRight={stepPost,o};if((s.q.t=='L'||s.q.t=='R')&&o>1){LO=o;}else if(s.q.t=='U'||s.q.t=='D'){room=true;for(size_t l=0;l<L.size();l++)if((L[l].second==N||L[l].second==-N)&&un(L[l].first).first==s.q.i)postSet.insert(l+2);}}else outRight={xa,xb};
 // ends: squares of ctx strands after the core = exit; before = entrance
 set<Pt> cur;vector<char> used(G.size(),0);{// follow forward from qs (or strand order)
  int a=qs>=0?qs:-1;if(a<0)for(size_t i=0;i<G.size();i++)if(!G[i].ctx){a=i;break;}Pt e=G[a].e;for(int it=0;it<9;it++){int nx=-1;for(int s:starts[e])if(!used[s]){nx=s;if(!G[s].ctx)break;}if(nx<0){endKind[id(e)]=1;break;}if(G[nx].ctx){for(auto&s:G[nx].s)endKind[id(s.k)]=1;break;}used[nx]=1;e=G[nx].e;}
 }
 {set<Pt> en;for(auto&g:G)if(!g.ctx)en.insert(g.e);for(auto&g:G)if(g.ctx&&en.count(g.s[0].k))for(auto&q:g.s)endKind[id(q.k)]=1;}// every way out: a fork has two
 V.push_back({});V[0].st=1;auto addRoot=[&](const vector<pair<int,u8>>&d,int a){Pos z=P;int i=getNode(d,0);if(V[i].root<0){V[i].root=a;Qu.push_back(i);}P=z;};int nr=0;vector<int> roots;
 for(size_t a=0;a<G.size();a++){auto&g=G[a];if(g.ctx)continue;memcpy(B,B0,NN);P={0,slot(g.X),slot(g.Y),0};if(getenv("RIGHT")){}
  // is this strand in a right state? else it is entered without the guard
  bool wrong=false;if(LO&&P.a!=LO&&P.b!=LO)wrong=true;if(wrong)P.t=2;bool post=false;for(size_t k=0;k<g.s.size();k++){auto&s=g.s[k];if(s.ty==3)break;P.k=id(s.k);if(endKind[P.k])break;if(wrong&&post)break;vector<pair<int,u8>> d;for(int i=0;i<NN;i++)if(B[i]!=B0[i])d.push_back({i,B[i]});Pos sv=P;addRoot(d,a*100+k);if(LO&&!wrong&&false){}P=sv;if(s.ty==0){B[id(s.f)]=0;B[id(s.t)]=10;}else{int&q=s.ty==1?P.a:P.b;q=slot(s.q);post=true;}}}
 // the plan itself: every planned move leaves exactly one answer ; lines cannot be entered
 int posi=0;bool VV=getenv("V")!=0;for(size_t a=0;a<G.size();a++){auto&g=G[a];if(g.ctx)continue;memcpy(B,B0,NN);P={0,slot(g.X),slot(g.Y),0};for(size_t k=0;k<g.s.size();k++){auto&s=g.s[k];if(s.ty==3)break;P.k=id(s.k);B[P.k]=6;if(att()){posi++;if(VV)printf("  plan %zu %zu: in check before\n",a,k);}
   Pos sv=P;if(s.ty==0){B[id(s.f)]=0;B[id(s.t)]=10;}else{int&q=s.ty==1?P.a:P.b;q=slot(s.q);}Pt nx=k+1<g.s.size()?g.s[k+1].k:g.e;if(!att()){posi++;if(VV)printf("  plan %zu %zu: no check\n",a,k);}vector<Pt> o;answers(o);bool got=false;for(auto&z:o){Und v=doB(z.first,z.second);bool leg=!att();v.undo();if(!leg)continue;if(z.first==sv.k&&z.second==id(nx)){got=true;continue;}posi++;Pt x=un(z.first),y=un(z.second);if(VV)printf("  plan %zu %zu K(%d,%d): also %d(%d,%d)-(%d,%d)\n",a,k,s.k.first,s.k.second,B[z.first],x.first,x.second,y.first,y.second);}if(!got){posi++;if(VV)printf("  plan %zu %zu: next step illegal\n",a,k);}B[P.k]=0;}}
 memcpy(B,B0,NN);for(auto&l:L)for(int q=l.first-l.second;inner(1,q);q-=l.second){if(B[q])break;bool en=false;for(int z=0;z<8;z++){int e=walk(DIRS[z],q);u8 c=B[e];if(c==5||(z<4&&c==4)||(z>=4&&c==3))en=true;}for(int D:HOPS)if(B[q+D]==2)en=true;if(B[q+N]==1)en=true;if(en){Pt x=un(q);bool ks=false;for(auto&g:G){for(auto&s:g.s)if(s.k==x)ks=true;}if(!ks){posi++;if(VV)printf("  line square (%d,%d) can be entered\n",x.first,x.second);}}}
 memcpy(B,B0,NN);
 if(LO&&!getenv("NOX")){auto&g=G[qs];Pt k0=g.s[0].k;for(int z=0;z<4;z++){P={id(k0),z==0?1:z==1?1:z==2?LO:1,z==0?1:0,(u8)(z==2?0:2)};if(z==3)continue;addRoot({},9000+z);}}
 size_t NL=getenv("NL")?atol(getenv("NL")):20000;clock_t c0=clock();size_t ex=0;while(!Qu.empty()&&V.size()<NL){int i=Qu.front();Qu.pop_front();if(V[i].st)continue;expand(i);ex++;}
 int bad=0,rt=0;string msg;for(size_t i=0;i<V.size();i++)if(V[i].root>=0){rt++;if(V[i].st==2){bad++;Pt p=un(V[i].p.k);if(getenv("V")){string mm;for(size_t c=0;c<V[i].mv.size();c++){bool al=true;if(c<V[i].ans.size()){for(int x:V[i].ans[c])if(V[x].st!=2)al=false;}else break;if(al){auto&m=V[i].mv[c];Pt a=un(m.f),b=un(m.t);mm+=m.q?(m.t>=0?" Q"+to_string(m.q)+">("+to_string(b.first)+","+to_string(b.second)+")":" Q"+to_string(m.q)+">line"+to_string(-m.t)):" ("+to_string(a.first)+","+to_string(a.second)+")-("+to_string(b.first)+","+to_string(b.second)+")"+(m.c==10?"N":"P");}}printf("  loses: root %d K(%d,%d) a %d b %d t %d:%s\n",V[i].root,p.first,p.second,V[i].p.a,V[i].p.b,V[i].p.t,mm.c_str());}}}
 // size of the closed set
 vector<char> vis(V.size(),0);vector<int> st;for(size_t i=0;i<V.size();i++)if(V[i].root>=0&&V[i].st==1){vis[i]=1;st.push_back(i);}int cl=0,leaf=0;while(st.size()){int x=st.back();st.pop_back();cl++;if(V[x].mv.empty())leaf++;for(size_t c=0;c<V[x].ans.size();c++){if(V[x].ch[c]<0)continue;int y=V[x].ans[c][V[x].ch[c]];if(y&&!vis[y]&&V[y].st==1){vis[y]=1;st.push_back(y);}}}
 if(getenv("DUMP")){for(size_t i=0;i<V.size();i++)if(vis[i]){Pt k=un(V[i].p.k);auto nm=[&](int a)->string{if(a==0)return "-";if(a==1)return "A";if(a>=1000){Pt z=un(a-1000);return "("+to_string(z.first)+","+to_string(z.second)+")";}Pt e=un(L[a-2].first);int D=L[a-2].second;return D==1?"R"+to_string(e.second):D==-1?"L"+to_string(e.second):D==N?"U"+to_string(e.first):"D"+to_string(e.first);};printf("%zu root %d t %d K(%d,%d) %s %s d:",i,V[i].root,V[i].p.t,k.first,k.second,nm(V[i].p.a).c_str(),nm(V[i].p.b).c_str());for(auto&x:V[i].d){Pt z=un(x.first);printf(" (%d,%d)%d",z.first,z.second,x.second);}printf(" ->");for(size_t c=0;c<V[i].ans.size();c++){if(V[i].ch[c]<0)printf(" ?");else printf(" %d",V[i].ans[c][V[i].ch[c]]);}printf("\n");}}
 printf("%s pos %d lost %d of %d roots, open %zu, nodes %zu expanded %zu, closed set %d (%d without checks), %.2fs%s\n",v[1],posi,bad,rt,Qu.size(),V.size(),ex,cl,leaf,double(clock()-c0)/CLOCKS_PER_SEC,V.size()>=NL?" LIMIT":"");}
