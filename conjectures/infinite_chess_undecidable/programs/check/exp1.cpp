// cert file.s strand state [ox oy] : window of 32x32 round the king and Black's plan, as Lean text
// env DEP (default 5), LEAN=1 prints Lean, else statistics
#include <bits/stdc++.h>
using namespace std;typedef unsigned char u8;typedef pair<int,int> Pt;
struct W{array<u8,1024> c;int k,a,b,u;};
static const int DIRS[8]={1,-1,32,-32,33,-33,31,-31};static const int HOPS[8]={65,-65,63,-63,34,-34,30,-30};static const int LOW[2]={-33,-31},HIGH[2]={33,31};
static vector<pair<int,int>> L; // border square, dir
static inline bool inner(int m,int i){int x=i&31,y=i>>5;return i>=0&&i<1024&&x>=m&&x+m<=31&&y>=m&&y+m<=31;}
static int walk(const W&s,int D,int i){for(int n=0;n<32;n++){i+=D;if(s.c[i])return i;}return 0;}
static int lineOf(int j,int D){for(size_t i=0;i<L.size();i++)if(L[i].first==j&&L[i].second==D)return i+2;return 0;}
static bool seen(const W&s,bool z,int D,int i){int e=walk(s,D,i);if(s.c[e]==13)return true;if(s.c[e]!=8)return false;int l=lineOf(e,D);return l==0?z:(l==s.a||l==s.b);}
static bool att(const W&s,bool z){for(int D:DIRS)if(seen(s,z,D,s.k))return true;for(int D:HOPS)if(s.c[s.k+D]==10)return true;for(int D:LOW)if(s.c[s.k+D]==9)return true;return false;}
struct Ms{vector<W> v;bool bad=false;};
static W mv(const W&s,int f,int t,int c){W r=s;r.c[f]=0;r.c[t]=c;return r;}
static bool comes(const W&s,int t,int a){for(int D:DIRS){int e=walk(s,D,t);if(a>=100){if(e==a-100)return true;}else if(s.c[e]==8){int l=lineOf(e,D);if(l==0||l==a)return true;}}return false;}
static void land(const W&s,int t,Ms&o){for(int q=0;q<2;q++){int a=q?s.b:s.a;if(!a||!comes(s,t,a))continue;W r=s;if(a>=100)r.c[a-100]=0;r.c[t]=13;(q?r.b:r.a)=100+t;r.u=s.u==0?1+q:3;o.v.push_back(r);}}
static void exitQ(const W&s,int l,Ms&o){if(!l){o.bad=true;return;}for(int q=0;q<2;q++){int a=q?s.b:s.a;if(!a||a==l)continue;W r=s;if(a>=100)r.c[a-100]=0;(q?r.b:r.a)=l;r.u=s.u==0?1+q:3;o.v.push_back(r);}}
static void disc(const W&s,int j,int D,Ms&o){if(!inner(3,j)){o.bad=true;return;}if(!seen(s,true,D,j))return;if(s.c[j]==10){for(int E:HOPS)if(s.c[j+E]<8)o.v.push_back(mv(s,j,j+E,10));}else{if(!s.c[j+32])o.v.push_back(mv(s,j,j+32,9));for(int E:HIGH)if(s.c[j+E]&&s.c[j+E]<8)o.v.push_back(mv(s,j,j+E,9));}}
static void moves(const W&s,Ms&o){if(!inner(5,s.k)){o.bad=true;return;}for(int D:HOPS)if(s.c[s.k+D]<8)for(int E:HOPS)if(s.c[s.k+D+E]==10)o.v.push_back(mv(s,s.k+D+E,s.k+D,10));
 for(int D:LOW){int t=s.k+D;if(!s.c[t]){if(s.c[t-32]==9)o.v.push_back(mv(s,t-32,t,9));}else if(s.c[t]<8)for(int E:LOW)if(s.c[t+E]==9)o.v.push_back(mv(s,t+E,t,9));}
 for(int D:DIRS){int i=s.k;for(int n=0;;n++){int t=i+D;u8 c=s.c[t];if(!c){land(s,t,o);i=t;continue;}if(c<8){if(inner(1,t))land(s,t,o);else o.bad=true;}else if(c==8)exitQ(s,lineOf(t,D),o);else if(c==13);else disc(s,t,D,o);break;}}}
struct C{int s,t,i;shared_ptr<vector<C>> c;int sz;};// i>=0 stop
static vector<W> T;static bool relaxOK(const W&);static int addT(const W&);static int RX=getenv("RX")?atoi(getenv("RX")):2;static long nodes=0;static long LIM=2000000;
static bool same(const W&x,const W&y){return x.k==y.k&&x.a==y.a&&x.b==y.b&&x.u<=2&&x.c==y.c;}
static W rep(const W&s,int f,int t){W r=s;u8 c=s.c[f];r.c[f]=0;r.c[t]=c;if(c==6)r.k=t;if(r.a==100+t)r.a=0;if(r.b==100+t)r.b=0;return r;}
static void cands(const W&s,vector<Pt>&o){ // checkers
 vector<int> ch;vector<int> ray;for(int D:HOPS)if(s.c[s.k+D]==10)ch.push_back(s.k+D);for(int D:LOW)if(s.c[s.k+D]==9)ch.push_back(s.k+D);int nq=0;vector<int> rs;for(int D:DIRS)if(seen(s,true,D,s.k)){nq++;int i=s.k;while(true){i+=D;if(s.c[i]){if(s.c[i]==13)rs.push_back(i);break;}rs.push_back(i);}}
 if(ch.size()+nq==1){vector<int> tg=ch;tg.insert(tg.end(),rs.begin(),rs.end());for(int t:tg){bool cap=s.c[t]!=0;for(int z=0;z<8;z++){int e=walk(s,DIRS[z],t);u8 c=s.c[e];if(inner(2,e)&&(c==5||(z<4&&c==4)||(z>=4&&c==3)))o.push_back({e,t});}for(int D:HOPS)if(s.c[t+D]==2&&inner(2,t+D))o.push_back({t+D,t});if(cap){for(int D:HIGH)if(s.c[t+D]==1&&inner(2,t+D))o.push_back({t+D,t});}else if(s.c[t+32]==1&&inner(2,t+32))o.push_back({t+32,t});}}
 for(int D:DIRS){int t=s.k+D;if((s.c[t]==0||s.c[t]>=9)&&inner(3,t))o.push_back({s.k,t});}}
struct H{size_t operator()(const string&x)const{return hash<string>()(x);}};static unordered_map<string,pair<int,int>> fail_;
static string key(const W&s,int d){string r((const char*)s.c.data(),1024);r.push_back(s.k&255);r.push_back(s.k>>8);for(int z:{s.a,s.b,s.u}){r.push_back(z&255);r.push_back(z>>8);}r.push_back(d);return r;}
static unordered_map<string,shared_ptr<vector<C>>> memo;
static shared_ptr<vector<C>> solve(const W&s,int d);
static bool answer(const W&m,int d,C&out){vector<Pt> cs;cands(m,cs);bool ok=false;int best=1<<30;for(auto&p:cs){W r=rep(m,p.first,p.second);if(att(r,true))continue;for(size_t i=0;i<T.size();i++)if(same(r,T[i])){out={p.first,p.second,(int)i,nullptr,1};return true;}}
 for(int e=0;e<=d&&!ok;e++){if(e==RX||(e==d&&d<RX))for(auto&p:cs){W r=rep(m,p.first,p.second);if(att(r,true)||!relaxOK(r))continue;out={p.first,p.second,addT(r),nullptr,1};return true;}for(auto&p:cs){W r=rep(m,p.first,p.second);if(att(r,true))continue;auto c=solve(r,e);if(c){int z=1;for(auto&x:*c)z+=x.sz;if(z<best){best=z;ok=true;out={p.first,p.second,-1,c,z};}}}}return ok;}
// all checks from s answered, at most d more levels
static shared_ptr<vector<C>> solve(const W&s,int d){if(++nodes>LIM)return nullptr;string k=key(s,d);auto it=memo.find(k);if(it!=memo.end())return it->second;Ms o;moves(s,o);shared_ptr<vector<C>> r;if(!o.bad){r=make_shared<vector<C>>();if(!o.v.empty()){if(d<=0)r=nullptr;else for(auto&m:o.v){C c;if(!answer(m,d-1,c)){r=nullptr;break;}r->push_back(c);}}}memo[k]=r;return r;}
static void show(const vector<C>&v,string&o,size_t i=0){ // S s t i r | G s t c r
 string close;for(auto&c:v){if(c.i>=0)o+="(S "+to_string(c.s)+" "+to_string(c.t)+" "+to_string(c.i)+" ";else{o+="(G "+to_string(c.s)+" "+to_string(c.t)+" ";show(*c.c,o);o+=" ";}close+=")";}o+="N"+close;}
static string hex(const W&s){string r="0x";bool st=false;for(int i=1023;i>=0;i--){int c=s.c[i];if(c||st){st=true;r+="0123456789abcdef"[c];}}return r;}
static string lst(const W&s){return "⟨"+hex(s)+", "+to_string(s.k)+", "+to_string(s.a)+", "+to_string(s.b)+", "+to_string(s.u)+"⟩";}
static function<bool(const W&)>*RF;static function<int(const W&)>*AF;static bool relaxOK(const W&r){return (*RF)(r);}static int addT(const W&r){return (*AF)(r);}
// ---- gadget file
struct Q{char t;int i;int j=0;};struct St{Pt k;int ty;Pt f,t;Q q;};struct Strand{vector<St> s;Pt e;Q X{'g',0},Y{'g',0};bool ctx=false;};static vector<Strand> G;
int main(int n,char**v){ifstream f(v[1]);string t;map<Pt,char> fl;vector<int> TR,SR;int HL=-999,HR=999;map<pair<int,char>,int> cols;auto addc=[&](Q q,int y){if(q.t!='U'&&q.t!='D')return;auto it=cols.find({q.i,q.t});if(it==cols.end())cols[{q.i,q.t}]=y;else it->second=q.t=='U'?min(it->second,y):max(it->second,y);};
 while(f>>t){if(t=="S"){int l;Strand s;string z;f>>l>>s.e.first>>s.e.second>>z>>s.X.t>>s.X.i>>s.Y.t>>s.Y.i;s.ctx=z=="J";for(int i=0;i<l;i++){St q;string w;f>>q.k.first>>q.k.second>>w;if(w=="N"){q.ty=0;f>>q.f.first>>q.f.second>>q.t.first>>q.t.second;}else if(w=="E")q.ty=3;else{q.ty=w=="X"?1:2;f>>q.q.t>>q.q.i;addc(q.q,q.k.second);}s.s.push_back(q);}G.push_back(s);}
  else if(t=="F"||t=="Z"){int x,y;char q;f>>x>>y>>q;fl[{x,y}]=q;}else if(t=="O"){int x,y;f>>x>>y;}else if(t=="C"){Q q;int st;f>>q.t>>q.i>>st;addc(q,st);}else if(t=="ROWS"){int m,q;f>>m;while(m--){f>>q;TR.push_back(q);}f>>m;while(m--){f>>q;SR.push_back(q);}}else if(t=="HALF")f>>HL>>HR;else if(t=="BOX"){int z;for(int i=0;i<4;i++)f>>z;}}
 int A=n>3?atoi(v[2]):-1,K=n>3?atoi(v[3]):-1;int DEPX=getenv("DEP")?atoi(getenv("DEP")):6;
 auto rowO=[&](int y){return count(TR.begin(),TR.end(),y)||count(SR.begin(),SR.end(),y);};auto rowT=[&](int y){return count(TR.begin(),TR.end(),y)>0;};auto rowS=[&](int y){return count(SR.begin(),SR.end(),y)>0;};
 map<Pt,char> B;auto base=[&](Pt p)->char{return rowO(p.second-1)&&!rowO(p.second)?'P':'p';};
 for(auto&z:fl)B[z.first]=z.second;for(int x=-70;x<=70;x++)for(int y=-70;y<=70;y++){Pt p{x,y};if(rowO(y)&&x>=HL&&x<=HR)B[p]='.';for(auto&c:cols)if(c.first.first==x&&(c.first.second=='U'?y>=c.second:y<=c.second))B[p]='.';}
 for(auto&g:G){for(auto&s:g.s){B[s.k]='.';if(!s.ty)B[s.f]=B[s.t]='.';}B[g.e]='.';}
 for(auto&g:G){set<Pt> se;for(auto&s:g.s)if(!s.ty){if(!se.count(s.f))B[s.f]='N';se.insert(s.f);se.insert(s.t);}}
 auto at=[&](Pt p){auto it=B.find(p);return it==B.end()?base(p):it->second;};
 struct Pos{map<Pt,char> d;Pt k;Q X,Y;int a,j;};vector<Pos> ps;
 for(size_t a=0;a<G.size();a++){auto&g=G[a];Pos p;p.X=g.X;p.Y=g.Y;for(size_t j=0;j<=g.s.size();j++){p.a=a;p.j=j;p.k=j<g.s.size()?g.s[j].k:g.e;ps.push_back(p);if(j==g.s.size())break;auto&s=g.s[j];if(s.ty==0){p.d[s.f]='.';p.d[s.t]='N';}else if(s.ty==1)p.X=s.q;else if(s.ty==2)p.Y=s.q;}}

 // closure over the whole gadget
 bool VB=getenv("V")!=0;size_t base_n=ps.size();vector<char> todo;for(auto&p:ps)todo.push_back(p.j<(int)G[p.a].s.size()&&!G[p.a].ctx&&G[p.a].s[p.j].ty!=3?1:0);
 auto code=[&](char c)->int{switch(c){case'.':return 0;case'p':return 1;case'n':return 2;case'b':return 3;case'r':return 4;case'q':return 5;case'P':return 9;case'N':return 10;case'Q':return 13;}cerr<<"piece "<<c<<"\n";exit(1);};static const char*UN=".pnbrqk..PN..Q";
 auto cur=[&](const Pos&p,Pt q){auto it=p.d.find(q);return it==p.d.end()?at(q):it->second;};
 auto isWh=[](char c){return c=='N'||c=='P';};
 {ifstream g(getenv("NODES"));string ln;auto has=[&](const Pos&p){for(size_t i=0;i<ps.size();i++){auto&q=ps[i];if(q.k!=p.k||q.X.t!=p.X.t||q.X.i!=p.X.i||q.X.j!=p.X.j||q.Y.t!=p.Y.t||q.Y.i!=p.Y.i||q.Y.j!=p.Y.j)continue;bool e=true;for(auto&z:q.d)if(z.second!=cur(p,z.first))e=false;for(auto&z:p.d)if(z.second!=cur(q,z.first))e=false;if(e)return true;}return false;};
  auto tok=[&](const string&s)->Q{if(s=="-")return Q{'g',0};if(s=="A")return Q{'A',0};if(s[0]=='('){int a,b;sscanf(s.c_str(),"(%d,%d)",&a,&b);return Q{'S',a,b};}return Q{s[0],atoi(s.c_str()+1)};};
  while(getline(g,ln)){istringstream is(ln);string t,a,b;int x,y;int z,r;if(!(is>>z>>t>>r))continue;if(t!="root")continue;is>>t>>x>>t;sscanf(t.c_str(),"K(%d,%d)",&x,&y);is>>a>>b>>t;Pos p;p.a=-1;p.j=-1;p.k={x,y};while(is>>t&&t[0]=='('){int c;sscanf(t.c_str(),"(%d,%d)%d",&x,&y,&c);p.d[{x,y}]=UN[c];}p.X=tok(a);p.Y=tok(b);for(int sw=0;sw<2;sw++){if(!has(p)){ps.push_back(p);todo.push_back(0);}swap(p.X,p.Y);}}}
 int leaks=0,done=0;long totsz=0;int maxsz=0;int added=0;
 if(A>=0){for(size_t i=0;i<ps.size();i++)todo[i]=ps[i].a==A&&ps[i].j==K;}
 bool again=true;while(again){again=false;for(size_t z=0;z<ps.size();z++){if(!todo[z])continue;if(todo[z]==2)continue;Pos P0=ps[z];Pt best;vector<C> cz;vector<int> src2;bool got=false;C dummy;string firstmsg;
  static const int OFF[][2]={{0,0},{-6,0},{6,0},{0,6},{0,-6},{-6,-6},{6,6},{-6,6},{6,-6}};
  for(auto&of:OFF){if(got)break;Pt o{P0.k.first-16+of[0],P0.k.second-16+of[1]};L.clear();T.clear();memo.clear();nodes=0;
  auto idx=[&](Pt p){return (p.second-o.second)*32+p.first-o.first;};auto in=[&](Pt p){int x=p.first-o.first,y=p.second-o.second;return x>=0&&x<32&&y>=0&&y<32;};
  for(int y=o.second+1;y<o.second+31;y++)if(rowO(y)){if(at({o.first+31,y})=='.'&&HR>90)L.push_back({idx({o.first+31,y}),1});if(at({o.first,y})=='.'&&HL<-90)L.push_back({idx({o.first,y}),-1});}
  for(auto&c:cols){int x=c.first.first;if(x<=o.first||x>=o.first+31)continue;if(c.first.second=='U'&&at({x,o.second+31})=='.')L.push_back({idx({x,o.second+31}),32});if(c.first.second=='D'&&at({x,o.second})=='.')L.push_back({idx({x,o.second}),-32});}
  auto slot=[&](Q q)->int{if(q.t=='g')return 0;if(q.t=='A')return 1;if(q.t=='S'){Pt z{q.i,q.j};return in(z)?100+idx(z):-1;}Pt e;int D;if(q.t=='R'){if(!rowT(q.i))return 1;e={o.first+31,q.i};D=1;}else if(q.t=='L'){if(!rowS(q.i))return 1;e={o.first,q.i};D=-1;}else if(q.t=='U'){e={q.i,o.second+31};D=32;}else{e={q.i,o.second};D=-32;}if(!in(e))return 1;int l=lineOf(idx(e),D);return l?l:1;};
  auto win=[&](const Pos&p,W&w)->bool{for(auto&y:p.d)if(!in(y.first)&&y.second!=cur(P0,y.first))return false;for(auto&y:P0.d)if(!in(y.first)&&y.second!=cur(p,y.first))return false;if(!in(p.k))return false;for(int i=0;i<1024;i++)w.c[i]=code(cur(p,{o.first+i%32,o.second+i/32}));for(int i=0;i<1024;i++)if(!inner(1,i)&&w.c[i]==0)w.c[i]=8;w.k=idx(p.k);w.c[w.k]=6;w.u=0;w.a=slot(p.X);w.b=slot(p.Y);return w.a>=0&&w.b>=0;};
  W s0;if(!win(P0,s0)){printf("no window\n");return 1;}vector<int> src;
  auto put2=[&](size_t i){W w;if(!win(ps[i],w)||!inner(3,w.k))return;for(int sw=0;sw<2;sw++){T.push_back(w);src.push_back(i);swap(w.a,w.b);}};for(size_t i=0;i<ps.size();i++)if(max(abs(ps[i].k.first-P0.k.first),abs(ps[i].k.second-P0.k.second))<=DEPX+2)put2(i);/* others cannot be reached in so few moves */
  static vector<int> sr;sr=src;static function<bool(const W&)> rf;static function<int(const W&)> af;
  rf=[&](const W&r){return false;if(r.a>=100||r.b>=100)return false;Pt k{o.first+r.k%32,o.second+r.k/32};static int RL2=getenv("RL2")?atoi(getenv("RL2")):0;if(r.a&&r.b){if(!RL2||r.u>2)return false;for(size_t i=0;i<base_n;i++)if(ps[i].k==k){int x=slot(ps[i].X),y=slot(ps[i].Y);if((x==r.a&&y==r.b)||(x==r.b&&y==r.a))return true;}return false;}
   if(RL2){for(size_t i=0;i<base_n;i++)if(ps[i].k==k)return true;return false;}
   for(size_t i=0;i<base_n;i++)if(ps[i].k==k){bool eq=true;for(auto&y:ps[i].d)if(!in(y.first)){if(isWh(y.second)||isWh(cur(P0,y.first)))if(y.second!=cur(P0,y.first))eq=false;}if(!eq)continue;for(int j=0;j<1024&&eq;j++){char c=cur(ps[i],{o.first+j%32,o.second+j/32});char e=r.c[j]==9?'P':r.c[j]==10?'N':'x';if(isWh(c)?c!=e:e!='x')eq=false;}if(eq)return true;}return false;};
  af=[&](const W&r){Pt k{o.first+r.k%32,o.second+r.k/32};Pos n;n.k=k;for(auto&y:P0.d)if(!in(y.first))n.d[y.first]=y.second;for(int j=0;j<1024;j++){if(!inner(1,j))continue;Pt q{o.first+j%32,o.second+j/32};char c=UN[r.c[j]];if(j==r.k)c='.';if(c!=at(q))n.d[q]=c;}auto un=[&](int a,Q x)->Q{if(a==0)return Q{'g',0};if(a==1)return x;auto l=L[a-2];int bx=o.first+l.first%32,by=o.second+l.first/32;if(l.second==1)return Q{'R',by};if(l.second==-1)return Q{'L',by};if(l.second==32)return Q{'U',bx};return Q{'D',bx};};n.X=un(r.a,P0.X);n.Y=un(r.b,P0.Y);
   bool act=true;n.a=-1;n.j=-1;for(size_t i=0;i<base_n;i++)if(ps[i].k==k){n.a=ps[i].a;n.j=ps[i].j;if(!(ps[i].j<(int)G[ps[i].a].s.size()&&!G[ps[i].a].ctx&&G[ps[i].a].s[ps[i].j].ty!=3))act=false;else{act=true;break;}}
   ps.push_back(n);todo.push_back(act);added++;int id=T.size();put2(ps.size()-1);if((int)T.size()==id){cerr<<"add?\n";exit(1);}return id;};
  RF=&rf;AF=&af;
  size_t ps0=ps.size();int ad0=added;auto undo=[&]{ps.resize(ps0);todo.resize(ps0);added=ad0;};
  if(att(s0,true)){printf("start in check\n");leaks++;got=true;break;}Ms o0;moves(s0,o0);if(o0.bad){if(firstmsg.empty())firstmsg="bad start";continue;}
  int tot=0;bool ok=true;cz.clear();src2=src;for(size_t y=0;y<o0.v.size()&&ok;y++){C c;if(!answer(o0.v[y],DEPX,c)){ok=false;if(firstmsg.empty()){const W&m=o0.v[y];string ds;for(int i=0;i<1024;i++)if(m.c[i]!=s0.c[i])ds+=" ("+to_string(o.first+i%32)+","+to_string(o.second+i/32)+")"+to_string(s0.c[i])+">"+to_string(m.c[i]);char bf[600];snprintf(bf,600,"a %d b %d ->%d %d%s nodes %ld",s0.a,s0.b,m.a,m.b,ds.c_str(),nodes);firstmsg=bf;}}else{tot+=c.sz;cz.push_back(c);}}
  if(!ok){undo();if(nodes>LIM||getenv("ONE"))break;continue;}got=true;todo[z]=2;done++;totsz+=tot;maxsz=max(maxsz,tot);}
  if(got&&A<0){function<void(vector<C>&)> us=[&](vector<C>&w){for(auto&c:w){if(c.i>=0){int q=src2[c.i];if(!todo[q]&&!(ps[q].a>=0&&(ps[q].j>=(int)G[ps[q].a].s.size()||G[ps[q].a].ctx))){todo[q]=1;if(q<=(int)z)again=true;}}else us(*c.c);}};us(cz);}
  if(!got){leaks++;string ds;for(auto&y:P0.d)if(z>=base_n)ds+=" ("+to_string(y.first.first)+","+to_string(y.first.second)+")"+y.second;printf("LEAK %s%d %d K(%d,%d) X %c%d Y %c%d%s: %s\n",z>=base_n?"added ":"",P0.a,P0.j,P0.k.first,P0.k.second,P0.X.t,P0.X.i,P0.Y.t,P0.Y.i,ds.c_str(),firstmsg.c_str());if(leaks>=(getenv("ML")?atoi(getenv("ML")):6))break;}}
 }
 printf("%s leaks %d checked %d added %d size %ld max %d\n",v[1],leaks,done,added,totsz,maxsz);}
