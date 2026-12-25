// floor file.fl out.tab : Black's table for one floor (Kit.tab, Kit.views, plans) with the rules of Window.lean, Kinds, Reach, Goal, Table, Maze.
// Every entry is one position; its plan ends in entries of the table or in gates. A position with a wrong state may stay only inside a piece.
// env V=1 messages ; RX depth from which new entries are taken (2) ; DEP deepest plan (7) ; FREE=1 new entries everywhere ; MAXE limit of entries
#include <bits/stdc++.h>
using namespace std;typedef unsigned char u8;typedef pair<int,int> Pt;typedef array<int,3> D3;
static int S1,T1,M,H;static vector<string> pic;static vector<vector<u8>> E;struct Row{int left,c,e;};static vector<Row> rows;static vector<array<int,2>> zr;static string unit;
static const char*UN=".pnbrqk..PN..Q";static int code(char c){switch(c){case'.':return 0;case'p':return 1;case'n':return 2;case'b':return 3;case'r':return 4;case'q':return 5;case'P':return 9;case'N':return 10;}cerr<<"piece "<<c<<"\n";exit(1);}
// ---- names
struct LT{int t=0,f=0,u=0,c=0,p=0;/*0 col f=x u=up ; 1 row f=left c ; 2 blk f=left c p*/bool operator==(const LT&o)const{return t==o.t&&f==o.f&&u==o.u&&c==o.c&&p==o.p;}int dir()const{return t==0?(u?32:-32):(f?-1:1);}};
struct TL{int e;LT l;};
enum{DEAD,LOC,HOME,L1,DN,L2,SH,AP};struct QK{int t=HOME,a=0,b=0;LT l;bool operator==(const QK&o)const{return t==o.t&&a==o.a&&b==o.b&&l==o.l;}};
static int col(int z){return z?T1:S1;}
static bool lineQ(const QK&q,int x,LT&o){switch(q.t){case DEAD:case LOC:return false;case HOME:case SH:o=LT{0,x,x,0,0};return true;case L1:o=LT{1,x,0,q.a,0};return true;case L2:o=LT{1,x,0,q.b,0};return true;case DN:o=LT{0,x,!x,0,0};return true;default:o=q.l;return true;}}
static int lvl(const QK&q){return q.t==AP?q.a:6;}
static bool fine(const LT&l,const LT&k){if(l.t==0&&k.t==0)return l.f!=k.f;if(l.t==1&&k.t>=1)return l.c!=k.c;if(l.t==2)return false;return true;}
static QK ap(LT l,int n){QK q;q.t=AP;q.a=n;q.l=l;return q;}static QK mk(int t,int a=0,int b=0){QK q;q.t=t;q.a=a;q.b=b;return q;}
static vector<QK> possF(int x,const QK&k,const LT&e){if(e.t==2)return {};LT l;bool has=lineQ(k,x,l);if(e.t==1){if(k.t==HOME)return {e.f==x?mk(L1,e.c):ap(e,8)};if(k.t==DN)return {e.f==x?mk(L2,k.a,e.c):ap(e,8)};if(has&&l.t==1)return l.f==e.f?vector<QK>{ap(e,lvl(k)+2)}:vector<QK>{};return {ap(e,lvl(k)+2)};}
 if(k.t==L1)return {e.f==x?(e.u==x?mk(HOME):mk(DN,k.a)):ap(e,8)};if(k.t==L2)return {e.f==x?(e.u==x?mk(SH,k.a,k.b):mk(DN,k.a)):ap(e,8)};if(has&&l.t==0)return l.u==e.u?vector<QK>{ap(e,lvl(k)+2)}:vector<QK>{};return {ap(e,lvl(k)+2)};}
// ---- a window
static int ox,oy;static vector<TL> TLs;static vector<pair<int,int>> L;
static bool freeR(int c,int a,int n){for(int i=a;i<a+n;i++)if(i<M&&E[c][i])return false;return true;}
static bool onSeg(const TL&e,int a,int b){int x=e.e%32+ox,y=e.e/32+oy;if(e.l.t==0)return a==col(e.l.f)&&(e.l.u?y<=b:b<=y);if(b!=e.l.c)return false;if(e.l.t==1)return e.l.f?a<=x:x<=a;return e.l.f?a<=x&&e.l.p<a:x<=a&&a<e.l.p;}
static bool inWin(int a,int b){return ox<a&&a<ox+31&&oy<b&&b<oy+31;}
static int num(int z,const QK&q){if(q.t==DEAD)return 0;if(q.t==LOC){if(inWin(q.a,q.b))return 100+(q.b-oy)*32+q.a-ox;for(size_t i=0;i<TLs.size();i++)if(onSeg(TLs[i],q.a,q.b))return i+2;return 1;}LT l;lineQ(q,z,l);for(size_t i=0;i<TLs.size();i++)if(TLs[i].l==l)return i+2;return 1;}
static bool placeOk(const QK&q,Pt k,bool glob=false){int n=H;switch(q.t){case LOC:return q.a<M&&q.b<n&&Pt(q.a,q.b)!=k&&((glob?abs(q.a-k.first)<=18&&abs(q.b-k.second)<=18:inWin(q.a,q.b))||E[q.b][q.a]==0/* a queen where a knight of the picture stood: only if a window has both her and the king */);case L1:case DN:return q.a<n;case L2:case SH:return q.a<n&&q.b<n;case AP:return q.a<=40&&(q.l.t==0||(q.l.t==1&&q.l.c<n)||q.l.t==2);default:return true;}}
static vector<QK> crossL(const LT&l0,const TL&e){if(l0.t==0&&e.l.t>=1){int a=col(l0.f);if(onSeg(e,a,e.l.c))return {mk(LOC,a,e.l.c)};return {};}if(l0.t==1&&e.l.t==0){int a=col(e.l.f),c=l0.c;if(onSeg(e,a,c)&&(!(c<oy||oy+32<=c)||(l0.f?freeR(c,0,a):freeR(c,a+1,M-(a+1)))))return {mk(LOC,a,c)};return {};}return {};}
static bool possQ(int z,const QK&q,int a,vector<QK>&o){o.clear();if(!a){o={mk(DEAD)};return true;}LT l0;bool has=lineQ(q,z,l0);if(a>=100){int x=ox+(a-100)%32,y=oy+(a-100)/32;if(q.t==DEAD)return false;if(q.t==LOC){o={mk(LOC,x,y)};return true;}if(l0.t==0?x==col(l0.f):l0.t==1?y==l0.c:true)o={mk(LOC,x,y)};return true;}
 if(!has||a==1||a-2>=(int)TLs.size())return false;auto&e=TLs[a-2];if(!fine(l0,e.l))return false;o=possF(z,q,e.l);for(auto&c:crossL(l0,e))o.push_back(c);return true;}
static bool possS(const QK&q,int a,vector<QK>&o){if(!a){o={mk(DEAD)};return true;}if(q.t==DEAD)return false;o={q};return true;}
// ---- game in the window
struct W{array<u8,1024> c;int k,a,b,u;};
static const int DIRS[8]={1,-1,32,-32,33,-33,31,-31};static const int HOPS[8]={65,-65,63,-63,34,-34,30,-30};static const int LOW[2]={-33,-31},HIGH[2]={33,31};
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
static void disc(const W&s,int j,int D,Ms&o){if(!inner(3,j)){o.bad=true;return;}if(!seen(s,true,D,j))return;if(s.c[j]==10){for(int F:HOPS)if(s.c[j+F]<8)o.v.push_back(mv(s,j,j+F,10));}else{if(!s.c[j+32])o.v.push_back(mv(s,j,j+32,9));for(int F:HIGH)if(s.c[j+F]&&s.c[j+F]<8)o.v.push_back(mv(s,j,j+F,9));}}
static void moves(const W&s,Ms&o){if(!inner(5,s.k)){o.bad=true;return;}for(int D:HOPS)if(s.c[s.k+D]<8)for(int F:HOPS)if(s.c[s.k+D+F]==10)o.v.push_back(mv(s,s.k+D+F,s.k+D,10));
 for(int D:LOW){int t=s.k+D;if(!s.c[t]){if(s.c[t-32]==9)o.v.push_back(mv(s,t-32,t,9));}else if(s.c[t]<8)for(int F:LOW)if(s.c[t+F]==9)o.v.push_back(mv(s,t+F,t,9));}
 for(int D:DIRS){int i=s.k;for(int n=0;;n++){int t=i+D;u8 c=s.c[t];if(!c){land(s,t,o);i=t;continue;}if(c<8){if(inner(1,t))land(s,t,o);else o.bad=true;}else if(c==8)exitQ(s,lineOf(t,D),o);else if(c==13);else disc(s,t,D,o);break;}}}
static W rep(const W&s,int f,int t){W r=s;u8 c=s.c[f];r.c[f]=0;r.c[t]=c;if(c==6)r.k=t;if(r.a==100+t)r.a=0;if(r.b==100+t)r.b=0;return r;}
static void cands(const W&s,vector<Pt>&o){vector<int> ch;for(int D:HOPS)if(s.c[s.k+D]==10)ch.push_back(s.k+D);for(int D:LOW)if(s.c[s.k+D]==9)ch.push_back(s.k+D);int nq=0;vector<int> rs;for(int D:DIRS)if(seen(s,true,D,s.k)){nq++;int i=s.k;while(true){i+=D;if(s.c[i]){if(s.c[i]==13)rs.push_back(i);break;}rs.push_back(i);}}
 if(ch.size()+nq==1){vector<int> tg=ch;tg.insert(tg.end(),rs.begin(),rs.end());for(int t:tg){bool cap=s.c[t]!=0;for(int z=0;z<8;z++){int e=walk(s,DIRS[z],t);u8 c=s.c[e];if(inner(2,e)&&(c==5||(z<4&&c==4)||(z>=4&&c==3)))o.push_back({e,t});}for(int D:HOPS)if(inner(2,t+D)&&s.c[t+D]==2)o.push_back({t+D,t});if(cap){for(int D:HIGH)if(inner(2,t+D)&&s.c[t+D]==1)o.push_back({t+D,t});}else if(inner(2,t+32)&&s.c[t+32]==1)o.push_back({t+32,t});}}
 for(int D:DIRS){int t=s.k+D;if((s.c[t]==0||s.c[t]>=9)&&inner(3,t))o.push_back({s.k,t});}}
// ---- labels: broken, meet, at up d port
static int labN(const string&s){static const string P="sabr";if(s=="broken")return -1;if(s=="meet")return 0;return 1+(s[0]=='T')*100+(s[1]-'0')*10+P.find(s[2]);}
static vector<tuple<int,string,int>> edges;static bool go(const string&ef,int a,int b){if(b==-1)return true;if(ef==""&&a==b)return true;for(auto&e:edges)if(get<0>(e)==a&&get<1>(e)==ef&&get<2>(e)==b)return true;return false;}static int DD=0;
// ---- positions
struct Pos{Pt k;vector<D3> d;QK X,Y;int lab;};struct Tg{Pt k;vector<D3> d;int a,b,u;};
struct C{int s,t,i;shared_ptr<vector<C>> c;int sz;};
struct Cand{int sc,s,t;char ty;/*0 nodes 1 finite 2 nothing to follow*/vector<int> js;};struct Chk{string key;vector<Cand> v;size_t c=0;};
struct Ent{Pos p;int st=0;/*0 new 1 done 2 lost 3 gate out*/bool plan=false,ent=false,built=false;int oi=-1;vector<Chk> ch;set<pair<int,int>> dp;int way=-1,step=0;Pt o;vector<TL> tl;vector<pair<int,int>> l;W s0;vector<C> cert;vector<Tg> T;vector<W> TW;vector<vector<int>> js;set<int> dep;int why=0;};
static deque<Ent> V;static map<pair<Pt,vector<D3>>,vector<int>> ix;static deque<int> Qu;static int cur=-1;
static bool wk(int z,const QK&q,const QK&r){if(q==r)return true;if(r.t!=AP||r.l.t==2)return false;LT l;return placeOk(q,{-1,-1},true)&&lineQ(q,z,l)&&l==r.l&&lvl(q)<=r.a;}
static bool zeroRow(int z,const QK&q){if(q.t!=L1)return false;for(auto&w:zr)if(w[0]==z&&w[1]==q.a)return true;return false;}
static bool fit(int lab,const QK&X,const QK&Y,const QK&X2,const QK&Y2,const Pos&p){if(wk(1,X2,p.X)&&wk(0,Y2,p.Y)&&(go("",lab,p.lab)||(zeroRow(1,X2)&&go("xz",lab,p.lab))||(zeroRow(0,Y2)&&go("yz",lab,p.lab))))return true;
 if(p.X.t==HOME&&wk(0,Y2,p.Y)&&X2.t==SH&&X.t==L2&&X.a==X2.a&&X.b==X2.b&&((X2.b==X2.a+DD&&go("xp",lab,p.lab))||(X2.a==X2.b+DD&&go("xm",lab,p.lab))))return true;
 if(p.Y.t==HOME&&wk(1,X2,p.X)&&Y2.t==SH&&Y.t==L2&&Y.a==Y2.a&&Y.b==Y2.b&&((Y2.a==Y2.b+DD&&go("yp",lab,p.lab))||(Y2.b==Y2.a+DD&&go("ym",lab,p.lab))))return true;return false;}
static map<Pt,vector<pair<int,int>>> stepAt;static vector<vector<char>> inPiece;static vector<vector<Pos>> WP;static bool FREE=getenv("FREE")!=0;static int RX=getenv("RX")?atoi(getenv("RX")):2;static int DEP=getenv("DEP")?atoi(getenv("DEP")):7;static bool VB=getenv("V")!=0;static size_t MAXE=getenv("MAXE")?atol(getenv("MAXE")):4000;
static bool allowed(const Pos&p){if(FREE)return true;auto it=stepAt.find(p.k);if(it==stepAt.end())return true;for(auto&z:it->second)if(inPiece[z.first][z.second])return true;return false;}
// position after the plan
static bool toTg(const W&r,Tg&t){if(r.u>2)return false;t.k={ox+r.k%32,oy+r.k/32};t.d.clear();t.a=r.a;t.b=r.b;t.u=r.u;for(int i=0;i<1024;i++){int c=r.c[i];if(c==8||c==13)continue;if(i==r.k)c=0;int e=E[oy+i/32][ox+i%32];if(c!=e){if(i==r.k&&!inner(1,i))return false;if(i==r.k)continue;if(!inner(1,i))return false;t.d.push_back({ox+i%32,oy+i/32,c});}}
 /* the king's square itself: an entry only if the picture has a piece there */{int e=E[t.k.second][t.k.first];if(e){t.d.push_back({t.k.first,t.k.second,0});sort(t.d.begin(),t.d.end(),[](const D3&a,const D3&b){return a[1]!=b[1]?a[1]<b[1]:a[0]<b[0];});}}return true;}
static bool goals(const Tg&t,const QK&X,const QK&Y,vector<pair<QK,QK>>&o){vector<QK> a,b;bool ok=t.u==0?possS(X,t.a,a)&&possS(Y,t.b,b):t.u==1?possQ(1,X,t.a,a)&&possS(Y,t.b,b):possS(X,t.a,a)&&possQ(0,Y,t.b,b);if(!ok)return false;o.clear();for(auto&x:a)for(auto&y:b)o.push_back({x,y});return true;}
static int find(const Pos&P0,const Tg&t,const QK&X,const QK&Y){auto it=ix.find({t.k,t.d});if(it==ix.end())return -1;for(int j:it->second)if(V[j].st!=2&&fit(P0.lab,P0.X,P0.Y,X,Y,V[j].p))return j;return -1;}
static QK wide(QK q){if(q.t==AP&&q.a<=40)q.a=q.a<=16?16:q.a<=28?28:40;return q;}
static bool samePos(const Pos&a,const Pos&b){return a.k==b.k&&a.d==b.d&&a.X==b.X&&a.Y==b.Y&&a.lab==b.lab;}
static int addE(const Pos&p){auto&v=ix[{p.k,p.d}];for(int j:v)if(samePos(V[j].p,p))return V[j].st==2?-1:j;V.push_back({});int i=V.size()-1;V[i].p=p;v.push_back(i);Qu.push_back(i);return i;}
static bool isPlan(const Pos&p){auto it=stepAt.find(p.k);if(it==stepAt.end())return false;for(auto&z:it->second)if(samePos(WP[z.first][z.second],p))return true;return false;}
static int nodeOf(const Pos&p){for(int j:ix[{p.k,p.d}])if(samePos(V[j].p,p))return j;auto&v=ix[{p.k,p.d}];V.push_back({});int i=V.size()-1;V[i].p=p;v.push_back(i);return i;}
// the positions that can follow the known position r ; false: nothing is claimed or not allowed ; js empty: nothing can follow
static bool follow(const Pos&P0,const W&r,vector<int>&js,Tg*out=nullptr){Tg t;js.clear();if(!toTg(r,t))return false;vector<pair<QK,QK>> g;if(!goals(t,P0.X,P0.Y,g))return false;vector<Pos> np;
 for(auto&q:g){int f=-1;auto it=ix.find({t.k,t.d});if(it!=ix.end())for(int j:it->second)if(V[j].st==3||V[j].plan||V[j].st==1)if(V[j].st!=2&&fit(P0.lab,P0.X,P0.Y,q.first,q.second,V[j].p)&&(f<0||V[j].p.lab==P0.lab))f=j;if(f>=0){js.push_back(f);continue;}
  Pos p{t.k,t.d,wide(q.first),wide(q.second),P0.lab};/* the end of an operation: she is at home again, if this is the planned place */QK hX=p.X.t==SH&&P0.X.t==L2?mk(HOME):p.X,hY=p.Y.t==SH&&P0.Y.t==L2?mk(HOME):p.Y;
  auto sa=stepAt.find(p.k);if(sa!=stepAt.end())for(auto&z:sa->second){auto&w=WP[z.first][z.second];if(w.d==p.d&&w.X==hX&&w.Y==hY&&fit(P0.lab,P0.X,P0.Y,q.first,q.second,w)){p=w;break;}}
  if(!isPlan(p)&&!allowed(p))return false;if(!placeOk(p.X,p.k,true)||!placeOk(p.Y,p.k,true))return false;js.push_back(nodeOf(p));}
 if(out)*out=t;return true;}
static long nodes=0;static long LIM=getenv("LIM")?atol(getenv("LIM")):300000;static int FIN=getenv("FIN")?atoi(getenv("FIN")):3;
static string key(const W&s,int d){string r((const char*)s.c.data(),1024);r.push_back(s.k&255);r.push_back(s.k>>8);for(int z:{s.a,s.b,s.u}){r.push_back(z&255);r.push_back(z>>8);}r.push_back(d);return r;}
static unordered_map<string,shared_ptr<vector<C>>> memo;static shared_ptr<vector<C>> solve(const W&s,int d);
static bool answer(const W&m,int d,C&out){vector<Pt> cs;cands(m,cs);bool ok=false;int best=1<<30;vector<pair<Pt,W>> v;for(auto&p:cs){W r=rep(m,p.first,p.second);if(!att(r,true))v.push_back({p,r});}for(int e=0;e<=d&&!ok;e++)for(auto&z:v){auto c=solve(z.second,e);if(c){int q=1;for(auto&x:*c)q+=x.sz;if(q<best){best=q;ok=true;out={z.first.first,z.first.second,-1,c,q};}}}return ok;}
static shared_ptr<vector<C>> solve(const W&s,int d){if(++nodes>LIM)return nullptr;W z=s;z.u=0;string k=key(z,d);auto it=memo.find(k);if(it!=memo.end())return it->second;Ms o;moves(s,o);shared_ptr<vector<C>> r;if(!o.bad&&o.v.size()<=(size_t)12*d){r=make_shared<vector<C>>();for(auto&m:o.v){C c;if(!answer(m,d-1,c)){r=nullptr;break;}r->push_back(c);}}memo[k]=r;return r;}
static shared_ptr<vector<C>> finite(const W&s){for(int e=0;e<=FIN;e++){auto c=solve(s,e);if(c)return c;}return nullptr;}
static const QK*wX=0,*wY=0;static void setWin(Pt o){ox=o.first;oy=o.second;TLs.clear();L.clear();for(int z=0;z<2;z++){int x=col(z)-ox;if(x>0&&x<31){TLs.push_back({31*32+x,LT{0,z,1,0,0}});TLs.push_back({x,LT{0,z,0,0,0}});}}
 // rows that run out of the window: to the end of the picture, or to a white pawn with something behind it (blk ; not if a queen is on that row, then nothing would be claimed)
 for(int y=1;y<31;y++)for(int f=0;f<2;f++){auto&R=E[oy+y];int x=f?ox:ox+31,d=f?-1:1;if(R[x])continue;int p=x+d;while(p>=0&&p<M&&!R[p])p+=d;int c=oy+y;if(p<0||p>=M)TLs.push_back({y*32+(f?0:31),LT{1,f,0,c,0}});
  else if(R[p]==9&&p+d>=0&&p+d<M&&R[p+d]){LT l;if(wX&&((lineQ(*wX,1,l)&&l.t==1&&l.c==c)||(lineQ(*wY,0,l)&&l.t==1&&l.c==c)))continue;TLs.push_back({y*32+(f?0:31),LT{2,f,0,c,p}});}}
 for(auto&t:TLs)L.push_back({t.e,t.l.dir()});}
static bool mkW(const Pos&p,W&w){for(int i=0;i<1024;i++)w.c[i]=E[oy+i/32][ox+i%32];auto in=[&](int x,int y){return inWin(x,y);};for(auto&z:p.d){if(!in(z[0],z[1]))return false;w.c[(z[1]-oy)*32+z[0]-ox]=z[2];}if(!in(p.k.first,p.k.second))return false;for(int i=0;i<1024;i++)if(!inner(1,i)&&!w.c[i])w.c[i]=8;w.a=num(1,p.X);w.b=num(0,p.Y);for(int q:{w.a,w.b})if(q>=100)w.c[q-100]=13;w.k=(p.k.second-oy)*32+p.k.first-ox;w.c[w.k]=6;w.u=0;return placeOk(p.X,p.k)&&placeOk(p.Y,p.k);}
static const int OFF[][2]={{0,0},{-5,0},{5,0},{0,5},{0,-5},{-5,-5},{5,5},{-5,5},{5,-5},{-10,0},{10,0},{0,10},{0,-10},{-10,-10},{10,10},{-10,10},{10,-10},{-3,0},{3,0},{0,3},{0,-3}};
static bool mateU=false;static map<string,pair<vector<C>,vector<W>>> cache;static long hits=0,solved=0;
static string wkey(const W&s){string k=key(s,0);for(auto&l:L){k.push_back(l.first&255);k.push_back(l.first>>8);k.push_back(l.second&255);}return k;}
static string show(const QK&q){static const char*N[]={"dead","loc","home","l1","dn","l2","sh","ap"};string s=N[q.t];if(q.t==LOC||q.t==L2||q.t==SH)s+=","+to_string(q.a)+","+to_string(q.b);else if(q.t==L1||q.t==DN)s+=","+to_string(q.a);else if(q.t==AP)s+=","+to_string(q.a)+","+to_string(q.l.t)+","+to_string(q.l.f)+","+to_string(q.l.u)+","+to_string(q.l.c);return s;}
static string lb(int l){if(l==-1)return "broken";if(l==0)return "meet";l--;return string(l/100?"T":"F")+to_string(l/10%10)+string(1,"sabr"[l%10]);}
static string shP(const Pos&p){string s="K("+to_string(p.k.first)+","+to_string(p.k.second)+") "+show(p.X)+" "+show(p.Y)+" "+lb(p.lab);for(auto&d:p.d)s+=" ("+to_string(d[0])+","+to_string(d[1])+")"+UN[d[2]];return s;}
// what a check looks like, whatever the window is
static string ckey(const W&m){string r;for(int i=0;i<1024;i++){int c=m.c[i];if(c==8||i==m.k)c=0;int e=E[oy+i/32][ox+i%32];if(c!=e){r+=to_string(ox+i%32)+","+to_string(oy+i/32)+":"+to_string(c)+" ";}}for(int a:{m.a,m.b}){r+="|";if(a>=100)r+="q"+to_string(ox+(a-100)%32)+","+to_string(oy+(a-100)/32);else if(a>=2){auto&l=TLs[a-2].l;r+=to_string(l.t)+","+to_string(l.f)+","+to_string(l.u)+","+to_string(l.c);}else r+=to_string(a);}return r;}
static string why;
// the windows in the order of the lines they show: a window without open lines first, then no queen can come in
static const int NOF=sizeof(OFF)/sizeof(OFF[0]);static map<Pt,array<u8,NOF>> ordM;
static const array<u8,NOF>&ordOf(Pt k){auto it=ordM.find(k);if(it!=ordM.end())return it->second;array<int,NOF> n;array<u8,NOF> o;for(int i=0;i<NOF;i++){int x=k.first-16+OFF[i][0],y=k.second-16+OFF[i][1];n[i]=0;for(int z=0;z<2;z++)if(col(z)>=x&&col(z)<=x+31)n[i]++;for(auto&r:rows)if(r.c>=y&&r.c<=y+31&&(r.left?x<=r.e:x+31>=r.e))n[i]++;o[i]=i;}stable_sort(o.begin(),o.end(),[&](int a,int b){return n[a]<n[b];});return ordM[k]=o;}
static bool openW(const Pos&p,int oi,W&s){auto&of=OFF[ordOf(p.k)[oi]];Pt o{p.k.first-16+of[0],p.k.second-16+of[1]};if(o.first<0||o.second<0||o.first+32>M||o.second+32>H)return false;wX=&p.X;wY=&p.Y;setWin(o);return mkW(p,s);}
static const int NO=sizeof(OFF)/sizeof(OFF[0]);
// HINT lines: positions of the closed lists of the rooms (king, squares that differ) ; answers that lead there are tried first
static set<vector<int>> hints;static vector<int> hkey(Pt k,vector<D3> d){sort(d.begin(),d.end());vector<int> r{k.first,k.second};for(auto&x:d){r.push_back(x[0]);r.push_back(x[1]);r.push_back(x[2]);}return r;}
static bool hinted(const Pos&p){return hints.size()&&hints.count(hkey(p.k,p.d));}
static int FAR=getenv("FAR")?atoi(getenv("FAR")):12;
static bool expand1(int i){ // one step: all checks and all answers
 Pos P=V[i].p;if(mateU&&P.lab==labN(unit.substr(0,1)+"0s")){V[i].st=1;return true;}
 for(int&oi=++V[i].oi;V[i].oi<NO;++V[i].oi){W s;if(!openW(P,V[i].oi,s))continue;if(att(s,true)){why="in check";return false;}Ms m;moves(s,m);if(m.bad){why+=" bad";continue;}memo.clear();nodes=0;vector<Chk> ch;bool ok=true;(void)oi;
  for(auto&w:m.v){Chk c;c.key=ckey(w);vector<Pt> cs;cands(w,cs);vector<pair<Pt,W>> v;for(auto&p:cs){W r=rep(w,p.first,p.second);if(!att(r,true))v.push_back({p,r});}bool fi=false;for(int e=0;e<=FIN&&!fi;e++)for(auto&z:v)if(solve(z.second,e)){c.v.push_back({-2000,z.first.first,z.first.second,1,{}});fi=true;break;}
   if(!fi)for(auto&z:v){vector<int> js;if(!follow(P,z.second,js))continue;bool dead=false;int sc=js.empty()?-3000:0;bool pl=js.size()>0,ex=true;for(int j:js){if(V[j].st==2)dead=true;if(!V[j].plan)pl=false;if(V[j].st!=1&&!V[j].plan)ex=false;}if(dead)continue;if(sc==0&&!js.empty()&&hinted(V[js[0]].p))sc=-2000;if(sc==0){if(pl)sc=-1000;else if(ex)sc=-500+V[js[0]].p.d.size();else{Ms o;moves(z.second,o);sc=(o.bad?100:o.v.size())*10+V[js[0]].p.d.size();/* not away from the squares where something has changed */auto&fp=V[js[0]].p;int fa=0;for(auto&x:fp.d)fa=max(fa,max(abs(x[0]-fp.k.first),abs(x[1]-fp.k.second)));if(fa>FAR)sc+=1000*(fa-FAR);}}c.v.push_back({sc,z.first.first,z.first.second,(char)(js.empty()?2:0),js});}
   if(c.v.empty()){ok=false;why+="\n   off "+to_string(V[i].oi)+": "+c.key;break;}stable_sort(c.v.begin(),c.v.end(),[](const Cand&a,const Cand&b){return a.sc<b.sc;});for(auto&x:c.v){x.s=(oy+x.s/32)*M+ox+x.s%32;x.t=(oy+x.t/32)*M+ox+x.t%32;}static bool HD=getenv("HD")!=0;if(HD&&c.v[0].sc>-2000&&hinted(P)){printf("OUT of the lists: %s\n   check %s\n",shP(P).c_str(),c.key.c_str());for(auto&x:c.v)printf("   %d,%d>%d,%d sc %d: %s\n",x.s%M,x.s/M,x.t%M,x.t/M,x.sc,x.js.empty()?"":shP(V[x.js[0]].p).c_str());}ch.push_back(c);}
  if(!ok)continue;V[i].ch=ch;V[i].st=1;for(size_t c=0;c<ch.size();c++)for(int j:ch[c].v[0].js){V[j].dp.insert({i,(int)c});if(V[j].st==0)Qu.push_back(j);}return true;}
 return false;}
static long lostN=0;
// PATH=n: how the search came to the first n lost positions
static void pathOf(int x){vector<int> pr(V.size(),-2);deque<int> q{x};pr[x]=-1;int e=-1;while(q.size()&&e<0){int i=q.front();q.pop_front();if(V[i].plan){e=i;break;}for(auto&d:V[i].dp)if(pr[d.first]==-2){pr[d.first]=i;q.push_back(d.first);}}for(int i=e;i>=0;i=pr[i])printf("   path %d %s%s\n",i,shP(V[i].p).c_str(),hinted(V[i].p)?" (in the lists)":"");}

static void lose(int i0){vector<int> st{i0};while(st.size()){int x=st.back();st.pop_back();if(V[x].st==2)continue;
  if(V[x].st==1&&V[x].oi<NO){/* try another window later */V[x].st=0;V[x].ch.clear();if(expand1(x))continue;}
  V[x].st=2;lostN++;static int PN=getenv("PATHS")?atoi(getenv("PATHS")):0;if(PN>0){PN--;printf("lost %d\n",x);pathOf(x);}if(VB)printf("LOST%s %d %s: %s\n",hinted(V[x].p)?"H":"",x,shP(V[x].p).c_str(),why.substr(0,600).c_str());why.clear();auto dp=V[x].dp;for(auto&d:dp){auto&e=V[d.first];if(e.st!=1||d.second>=(int)e.ch.size())continue;auto&c=e.ch[d.second];if(c.c>=c.v.size())continue;bool uses=false;for(int j:c.v[c.c].js)if(j==x)uses=true;if(!uses)continue;while(c.c<c.v.size()){bool ok=true;for(int j:c.v[c.c].js)if(V[j].st==2)ok=false;if(ok)break;c.c++;}
   if(c.c==c.v.size())st.push_back(d.first);else for(int j:c.v[c.c].js){V[j].dp.insert(d);if(V[j].st==0)Qu.push_back(j);}}}}
// ---- phase 2: certificates from the strategy ; entries are chosen on the way
static int MAXD=getenv("MAXD")?atoi(getenv("MAXD")):5,BIG=getenv("BIG")?atoi(getenv("BIG")):60;static deque<int> Qe;static void mkEnt(int j){if(V[j].st==3||V[j].ent)return;V[j].ent=true;Qe.push_back(j);}
static int tIdx(Ent&f,const W&r,const Tg&t,const vector<int>&js){for(size_t j=0;j<f.TW.size();j++){auto&y=f.TW[j];if(y.k==r.k&&y.a==r.a&&y.b==r.b&&y.u==r.u&&y.c==r.c)return j;}f.TW.push_back(r);f.T.push_back(t);f.js.push_back(js);return f.TW.size()-1;}
static vector<int> anc;
static bool rec(Ent&f,const W&s,int nd,int d,vector<C>&out){Ms o;moves(s,o);if(o.bad)return false;Pos P=V[nd].p;unordered_map<string,int> mp;for(size_t i=0;i<V[nd].ch.size();i++)mp[V[nd].ch[i].key]=i;
 for(auto&w:o.v){C c;c.i=-1;auto it=mp.find(ckey(w));if(it==mp.end()){bool ok=false;vector<Pt> cs;cands(w,cs);for(auto&p:cs){W r=rep(w,p.first,p.second);if(att(r,true))continue;auto q=finite(r);if(q){int z=1;for(auto&x:*q)z+=x.sz;c={p.first,p.second,-1,q,z};ok=true;break;}}if(!ok)return false;out.push_back(c);continue;}
  auto&k=V[nd].ch[it->second];auto x=k.v[k.c];int sx=x.s%M-ox,sy=x.s/M-oy,tx=x.t%M-ox,ty=x.t/M-oy;if(sx<0||sx>31||sy<0||sy>31||tx<0||tx>31||ty<0||ty>31)return false;c.s=sy*32+sx;c.t=ty*32+tx;if(!inner(2,c.s))return false;W r=rep(w,c.s,c.t);if(!inner(3,r.k)||att(r,true))return false;
  if(x.ty==1){auto q=finite(r);if(!q)return false;int z=1;for(auto&y:*q)z+=y.sz;c.c=q;c.sz=z;out.push_back(c);continue;}
  W r1=r;if(r.u==3||s.u){r1.u=(w.a!=s.a)?1:(w.b!=s.b)?2:0;}
  if(x.ty==0&&x.js.size()==1){int j=x.js[0];bool an=find(anc.begin(),anc.end(),j)!=anc.end();if(!V[j].ent&&V[j].st==1&&!an&&d<MAXD&&!(V[j].plan&&false)){auto q=make_shared<vector<C>>();size_t t0=f.TW.size();W r2=r;anc.push_back(j);bool ok=rec(f,r2,j,d+1,*q);anc.pop_back();int z=1;if(ok)for(auto&y:*q)z+=y.sz;if(ok&&(z<=BIG||V[j].plan)){c.c=q;c.sz=z;out.push_back(c);continue;}f.TW.resize(t0);f.T.resize(t0);f.js.resize(t0);}}
  if(r.u>2)return false;Tg t;vector<int> js;if(!toTg(r,t))return false;if(s.u&&r.u!=r1.u&&!(r.u==s.u))return false;js=x.js;/* the goal lists are taken from the entry itself */vector<pair<QK,QK>> g;if(!goals(t,f.p.X,f.p.Y,g))return false;vector<int> j2;for(auto&q:g){int u=-1;auto it=ix.find({t.k,t.d});if(it!=ix.end())for(int j:it->second)if((V[j].st==1||V[j].st==3)&&fit(f.p.lab,f.p.X,f.p.Y,q.first,q.second,V[j].p)&&(u<0||V[j].ent||V[j].st==3))u=j;if(u<0)return false;j2.push_back(u);}
  c.i=tIdx(f,r,t,j2);c.sz=1;out.push_back(c);}
 return true;}
static bool build(int i){if(mateU&&V[i].p.lab==labN(unit.substr(0,1)+"0s"))return true;
 for(int pass=0;pass<2;pass++)for(int q=0;q<NO;q++){int oi=q==0?V[i].oi:q-1;if(q&&oi==V[i].oi)continue;W s;if(!openW(V[i].p,oi,s))continue;Ent f;f.p=V[i].p;f.s0=s;f.o={ox,oy};f.tl=TLs;f.l=L;string wk_=wkey(s);auto it=cache.find(wk_);if(pass==0){if(it==cache.end())continue;f.cert=it->second.first;bool ok=true;for(auto&r:it->second.second){Tg t;if(!toTg(r,t)){ok=false;break;}vector<pair<QK,QK>> g;if(!goals(t,f.p.X,f.p.Y,g)){ok=false;break;}vector<int> j2;for(auto&q:g){int u=-1;auto z=ix.find({t.k,t.d});if(z!=ix.end())for(int j:z->second)if((V[j].st==1||V[j].st==3)&&fit(f.p.lab,f.p.X,f.p.Y,q.first,q.second,V[j].p)&&(u<0||V[j].ent||V[j].st==3))u=j;if(u<0){ok=false;break;}j2.push_back(u);}if(!ok)break;f.T.push_back(t);f.TW.push_back(r);f.js.push_back(j2);}if(!ok)continue;hits++;}
  else{memo.clear();nodes=0;anc={i};if(!rec(f,s,i,0,f.cert))continue;cache[wk_]={f.cert,f.TW};solved++;}
  auto&e=V[i];e.cert=f.cert;e.T=f.T;e.TW=f.TW;e.js=f.js;e.o=f.o;e.tl=f.tl;e.l=f.l;e.s0=f.s0;e.built=true;for(auto&j:e.js)for(int z:j)mkEnt(z);return true;}
 return false;}
static void showC(const vector<C>&v,string&o){int n=0;for(auto&c:v){if(c.i>=0)o+="(S "+to_string(c.s)+" "+to_string(c.t)+" "+to_string(c.i)+" ";else{o+="(G "+to_string(c.s)+" "+to_string(c.t)+" ";showC(*c.c,o);o+=" ";}n++;}o+="N"+string(n,')');}
static string hex(const W&s){string r="0x";bool st=false;for(int i=1023;i>=0;i--){int c=s.c[i];if(c||st){st=true;r+="0123456789abcdef"[c];}}return r;}
// a planned step of a far queen
static void step(QK&q,bool x,char w,int c){if(w==(x?'L':'R'))q=q.t==HOME?mk(L1,c):mk(L2,q.a,c);else if(w==(x?'D':'U'))q=mk(DN,q.a);else q=mk(HOME);}
int main(int n,char**v){ifstream f(v[1]);string t;vector<int> gatesOut;struct Wy{vector<Pos> p;};
 while(f>>t){if(t=="FLOOR")f>>unit;else if(t=="GEO")f>>S1>>T1>>M>>H;else if(t=="DD")f>>DD;else if(t=="ROW"){Row r;f>>r.left>>r.c>>r.e;rows.push_back(r);}else if(t=="ZR"){int a,b;f>>a>>b;zr.push_back({a,b});}
  else if(t=="EDGE"){string a,b,c;f>>a>>b>>c;edges.push_back({labN(a),b=="-"?"":b,labN(c)});}else if(t=="E"){pic.resize(H);for(auto&r:pic)f>>r;E.assign(H,vector<u8>(M));for(int y=0;y<H;y++)for(int x=0;x<M;x++)E[y][x]=code(pic[y][x]);}
  else if(t=="WAY"){int l;f>>l;vector<Pos> w;vector<char> ip;map<Pt,int> d;auto put=[&](Pt q,int c){if(c==E[q.second][q.first])d.erase(q);else d[q]=c;};QK X,Y;for(int i=0;i<=l;i++){Pos p;string z,lab;int pc=0,qn=0;char ty='N';Pt a,b;f>>p.k.first>>p.k.second;string pl;if(i<l){f>>z;if(z=="N"){f>>a.first>>a.second>>b.first>>b.second;}else{ty=z[0];f>>z>>qn;}}f>>lab>>pc;for(auto&x:d)p.d.push_back({x.first.first,x.first.second,x.second});sort(p.d.begin(),p.d.end(),[](const D3&a,const D3&b){return a[1]!=b[1]?a[1]<b[1]:a[0]<b[0];});p.X=X;p.Y=Y;p.lab=labN(lab);w.push_back(p);ip.push_back(pc);stepAt[p.k].push_back({(int)WP.size(),i});if(i<l&&ty=='N'){put(a,0);put(b,10);}if(i<l&&ty!='N')step(ty=='X'?X:Y,ty=='X',z[0],qn);}WP.push_back(w);inPiece.push_back(ip);}
  else if(t=="IN"||t=="OUT"){int a,b;f>>a>>b;auto&p=WP[a][b];int j=addE(p);if(t=="OUT"){V[j].st=3;}V[j].plan=true;}
  else if(t=="CUT"){int a,b;f>>a>>b;int j=addE(WP[a][b]);V[j].plan=true;}else if(t=="KM"){int a;for(int i=0;i<4;i++)f>>a;}
  else if(t=="MATE")mateU=true;else if(t=="HINT"){Pt k;int m;f>>k.first>>k.second>>m;vector<D3> d(m);for(auto&x:d)f>>x[0]>>x[1]>>x[2];hints.insert(hkey(k,d));}else {cerr<<"? "<<t<<"\n";return 1;}}
 clock_t c0=clock();vector<int> roots;for(size_t i=0;i<V.size();i++)if(V[i].plan)roots.push_back(i);size_t ex=0;static int PER=getenv("PER")?atoi(getenv("PER")):400;
 // only the positions that the present choices still need, the nearest first
 auto need=[&]{vector<char> seen(V.size(),0);deque<int> q;Qu.clear();for(int i:roots){seen[i]=1;q.push_back(i);}while(q.size()){int i=q.front();q.pop_front();if(V[i].st==0){Qu.push_back(i);continue;}if(V[i].st!=1)continue;for(auto&c:V[i].ch)if(c.c<c.v.size())for(int j:c.v[c.c].js)if(!seen[j]){seen[j]=1;q.push_back(j);}}};
 while(V.size()<MAXE*10){if(ex%PER==0||Qu.empty())need();if(Qu.empty())break;int i=Qu.front();Qu.pop_front();if(V[i].st)continue;ex++;why.clear();if(!expand1(i)){V[i].oi=NO;lose(i);}}
 if(getenv("TR")){ // TR="x y": how White wins from the lost position with the king there: the shortest tree of checks that have no answer
  int tx,ty;sscanf(getenv("TR"),"%d %d",&tx,&ty);struct Fc{string key;vector<pair<string,vector<int>>> a;};size_t N=V.size();vector<vector<Fc>> F(N);vector<int> rk(N,1<<29),bs(N,-1);
  for(size_t i=0;i<N;i++)if(V[i].st==2){Pos P=V[i].p;W s;int oi=0;while(oi<NO&&!openW(P,oi,s))oi++;if(oi==NO||att(s,true))continue;Ms m;moves(s,m);if(m.bad)continue;
    for(auto&w:m.v){Fc f;f.key=ckey(w);vector<Pt> cs;cands(w,cs);bool ok=false;for(auto&p:cs){W r=rep(w,p.first,p.second);if(att(r,true))continue;memo.clear();nodes=0;auto xy=[&](int q){return "("+to_string(ox+q%32)+","+to_string(oy+q/32)+")";};string o=xy(p.first)+">"+xy(p.second);if(finite(r)){ok=true;break;}vector<int> js;if(!follow(P,r,js)){f.a.push_back({o+" not allowed",{}});continue;}bool d=false;for(int j:js)if(V[j].st==2||j>=(int)N)d=true;if(!d){ok=true;break;}f.a.push_back({o,js});}if(!ok)F[i].push_back(f);}}
  for(size_t i=0;i<N;i++)if(V[i].st==2&&F[i].empty())rk[i]=1;
  for(bool ch=true;ch;){ch=false;for(size_t i=0;i<N;i++)for(size_t c=0;c<F[i].size();c++){int m=0;for(auto&a:F[i][c].a){int b=a.second.empty()?0:1<<29;for(int j:a.second)if(j<(int)N)b=min(b,rk[j]);else b=0;m=max(m,b);}if(m+1<rk[i]){rk[i]=m+1;bs[i]=c;ch=true;}}}
  int at=-1;for(size_t i=0;i<N;i++)if(V[i].st==2&&V[i].p.k==Pt(tx,ty)&&V[i].p.d.empty()&&(at<0||rk[i]<rk[at]))at=i;
  while(at>=0&&bs[at]>=0){printf("RANK %d %s\n  check %s\n",rk[at],shP(V[at].p).c_str(),F[at][bs[at]].key.c_str());int nx=-1;for(auto&a:F[at][bs[at]].a){printf("    %s",a.first.c_str());for(int j:a.second)printf(" #%d rank %d",j,j<(int)N?rk[j]:0);printf("\n");for(int j:a.second)if(j<(int)N&&rk[j]<rk[at]&&(nx<0||rk[j]>rk[nx]))nx=j;}at=nx;}
  if(at>=0)printf("END %s\n",shP(V[at].p).c_str());}
 int planLost=0;for(int i:roots)if(V[i].st==2){planLost++;printf("  plan position lost: %s\n",shP(V[i].p).c_str());}double t1=double(clock()-c0)/CLOCKS_PER_SEC;int left=Qu.size();
 if(planLost||left){printf("%s: NOT CLOSED, plan positions lost %d of %zu, nodes %zu, expanded %zu, lost %ld, left %d, %.1fs\n",unit.c_str(),planLost,roots.size(),V.size(),ex,lostN,left,t1);return 1;}
 int fail=0;for(int i:roots)mkEnt(i);while(Qe.size()){int i=Qe.front();Qe.pop_front();if(!build(i)){fail++;if(fail<20)printf("  no certificate: %s\n",shP(V[i].p).c_str());}}
 vector<char> vis(V.size(),0);int cnt=0,wr=0,lost=lostN,open=fail;map<string,int> pl;long sz=0;vector<int> nr(V.size(),-1);for(size_t i=0;i<V.size();i++)if(V[i].ent){vis[i]=1;nr[i]=cnt++;if(!V[i].plan)wr++;}
 if(n>2){ofstream g(v[2]);int go_=0;for(size_t i=0;i<V.size();i++)if(V[i].st==3)nr[i]=100000+go_++;for(size_t i=0;i<V.size();i++)if(V[i].ent){auto&e=V[i];g<<"ENT "<<nr[i]<<" "<<e.p.k.first<<" "<<e.p.k.second<<" "<<lb(e.p.lab)<<" "<<show(e.p.X)<<" "<<show(e.p.Y)<<" "<<e.p.d.size();for(auto&d:e.p.d)g<<" "<<d[0]<<" "<<d[1]<<" "<<d[2];g<<"\n";if(mateU&&e.p.lab==labN(unit.substr(0,1)+"0s"))continue;
   string o="[",ls="[";for(size_t q=0;q<e.l.size();q++){int D=e.l[q].second;o+=(q?", (":"(")+to_string(e.l[q].first)+", "+(D>0?"("+to_string(D)+", 0)":"(0, "+to_string(-D)+")")+")";}o+="]";auto ws=[&](const W&s){return "⟨"+hex(s)+", "+to_string(s.k)+", "+to_string(s.a)+", "+to_string(s.b)+", "+to_string(s.u)+"⟩";};string P=o+"\n"+ws(e.s0)+"\n[";for(size_t q=0;q<e.TW.size();q++)P+=(q?", ":"")+ws(e.TW[q]);P+="]\n";showC(e.cert,P);P+="\n";auto it=pl.find(P);int id;if(it==pl.end()){id=pl.size();pl[P]=id;g<<"PLAN "<<id<<"\n"<<P;}else id=it->second;
   g<<"VIEW "<<e.o.first<<" "<<e.o.second<<" "<<e.tl.size();for(auto&l:e.tl)g<<" "<<l.e<<" "<<l.l.t<<" "<<l.l.f<<" "<<l.l.u<<" "<<l.l.c<<" "<<l.l.p;g<<"\nUSE "<<id<<" "<<e.T.size()<<"\n";for(size_t q=0;q<e.T.size();q++){auto&t=e.T[q];g<<"T "<<t.k.first<<" "<<t.k.second<<" "<<t.d.size();for(auto&d:t.d)g<<" "<<d[0]<<" "<<d[1]<<" "<<d[2];g<<" "<<t.a<<" "<<t.b<<" "<<t.u<<" "<<e.js[q].size();for(int z:e.js[q])g<<" "<<nr[z];g<<"\n";}}}
 for(size_t i=0;i<V.size();i++)if(vis[i])for(auto&c:V[i].cert)sz+=c.sz;
 set<string> keys;for(size_t i=0;i<V.size();i++)if(vis[i]&&V[i].st==1&&V[i].cert.size()){ox=V[i].o.first;oy=V[i].o.second;L=V[i].l;keys.insert(wkey(V[i].s0));}
 if(VB)for(size_t i=0;i<V.size();i++)if(vis[i]&&!V[i].plan)printf("  extra %zu st %d %s from %d\n",i,V[i].st,shP(V[i].p).c_str(),V[i].why);
 printf("%s: %s entries %d (added %d), windows %zu, lost %d, open %d, plan nodes %ld, %.1fs\n",unit.c_str(),planLost||open?"NOT CLOSED":"closed",cnt,wr,keys.size(),lost,open,sz,double(clock()-c0)/CLOCKS_PER_SEC);}
