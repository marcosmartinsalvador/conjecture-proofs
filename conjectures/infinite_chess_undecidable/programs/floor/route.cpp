// route : the search of router.route as a library (same rules, same order, about 100 times faster). Built and called by router.py.
#include <bits/stdc++.h>
using namespace std;
struct Pc{int a,b,cx,cy,dx,dy,c,ty,n;const int*xs,*ys;int x0,x1,y0,y1;};// from state a (2*kind+phase/4) at the cut c to state b, cut moved by d, cost c ; ty 0 corridor 1 piece 2 over a column 3 over a row
static vector<Pc> P;static vector<int> by[16];static vector<vector<int>> store;
extern "C" void rt_add(int a,int b,int cx,int cy,int dx,int dy,int c,int ty,int n,const int*xs,const int*ys){
 store.push_back(vector<int>(xs,xs+n));store.push_back(vector<int>(ys,ys+n));Pc p{a,b,cx,cy,dx,dy,c,ty,n,0,0,0,0,0,0};P.push_back(p);size_t i=P.size()-1;by[a].push_back(i);
 for(size_t k=0;k<P.size();k++){P[k].xs=store[2*k].data();P[k].ys=store[2*k+1].data();}Pc&q=P[i];q.x0=*min_element(q.xs,q.xs+n);q.x1=*max_element(q.xs,q.xs+n);q.y0=*min_element(q.ys,q.ys+n);q.y1=*max_element(q.ys,q.ys+n);}
static vector<int> stamp;static int stc=0;
// occ, over, cross: H x W bytes (squares shifted by 40) ; soft: ints or null ; D: table of distances 16 x (2R+1)^2 ; col, row: 1 where a line may be crossed (index = square)
extern "C" int rt_route(const uint8_t*occ,const uint8_t*over,const uint8_t*cross,const int*soft,int W,int H,const uint16_t*D,int R,int ga,int gx,int gy,int sa,int sx,int sy,const uint8_t*col,const uint8_t*row,const uint8_t*allow,int limit,int*out,int*info){
 int N=2*R+1;auto far=[&](int a,int x,int y)->int{x-=gx;y-=gy;int e=0;if(abs(y)>R){e=(abs(y)-R+7)/8*8;y-=y>0?e:-e;}if(abs(x)>R)return 65535;return e+D[((size_t)a*N+y+R)*N+x+R];};
 struct Nd{int st,x,y,par,pc;};// pc: the part that leads here, par: node before it
 vector<Nd> nd;struct Hp{int f,mc,cnt,node;bool paid;bool operator<(const Hp&o)const{return f!=o.f?f>o.f:mc!=o.mc?mc>o.mc:cnt>o.cnt;}};priority_queue<Hp> Q;vector<char> done((size_t)16*W*H,0);
 if((int)stamp.size()!=W*H){stamp.assign(W*H,0);stc=0;}
 auto id=[&](int a,int x,int y)->long{x+=40;y+=40;if(x<0||y<0||x>=W||y>=H)return -1;return ((long)a*H+y)*W+x;};
 int cnt=0,pops=0;nd.push_back({sa,sx,sy,-1,-1});Q.push({far(sa,sx,sy),0,0,0,true});
 while(!Q.empty()){Hp h=Q.top();Q.pop();if(h.f>=60000)break;int c=-h.mc;Nd n=nd[h.node];long s=id(n.st,n.x,n.y);if(s<0||done[s])continue;
  if(n.par>=0&&!h.paid){Pc&p=P[n.pc];const Nd&b=nd[n.par];int ox=b.x-p.cx+40,oy=b.y-p.cy+40;if(ox+p.x0<0||oy+p.y0<0||ox+p.x1>=W||oy+p.y1>=H)continue;
   const uint8_t*A=p.ty==2?over:p.ty==3?cross:occ;bool bad=false;for(int i=0;i<p.n&&!bad;i++)bad=A[(oy+p.ys[i])*W+ox+p.xs[i]];if(bad)continue;
   // does it touch a part of the same way that is not its neighbour?
   stc++;for(int i=0;i<p.n;i++)stamp[(oy+p.ys[i])*W+ox+p.xs[i]]=stc;
   int X0=ox+p.x0,X1=ox+p.x1,Y0=oy+p.y0,Y1=oy+p.y1;int k=0;
   for(int v=n.par;nd[v].par>=0&&!bad;v=nd[v].par){const Nd&q=nd[nd[v].par];const Pc&r=P[nd[v].pc];if(++k<=1)continue;int ax=abs(q.x-b.x),ay=abs(q.y-b.y);if(ax+ay>=90||(p.ty==0&&r.ty==0&&max(ax,ay)>=24))continue;
    int rx=q.x-r.cx+40,ry=q.y-r.cy+40;if(rx+r.x1<X0||rx+r.x0>X1||ry+r.y1<Y0||ry+r.y0>Y1)continue;for(int i=0;i<r.n;i++)if(stamp[(ry+r.ys[i])*W+rx+r.xs[i]]==stc){bad=true;break;}}
   if(bad)continue;
   if(soft){int e=0;for(int i=0;i<p.n;i++)e+=soft[(oy+p.ys[i])*W+ox+p.xs[i]];if(e){Q.push({h.f+e,-c-e,++cnt,h.node,true});continue;}}}
  done[s]=1;pops++;
  if(n.st==ga&&n.x==gx&&n.y==gy){vector<int> r;for(int v=h.node;nd[v].par>=0;v=nd[v].par){const Nd&b=nd[nd[v].par];const Pc&p=P[nd[v].pc];r.push_back(b.y-p.cy);r.push_back(b.x-p.cx);r.push_back(nd[v].pc);}reverse(r.begin(),r.end());copy(r.begin(),r.end(),out);info[0]=c;info[1]=pops;return r.size()/3;}
  if(pops>limit)break;
  for(int i:by[n.st]){const Pc&p=P[i];if(p.ty){if(!allow[i])continue;int ox=n.x-p.cx,oy=n.y-p.cy;if(p.ty==2&&(ox+40<0||ox+40>=W||!(col[ox+40]&allow[i])))continue;if(p.ty==3&&(oy+40<0||oy+40>=H||!(row[oy+40]&allow[i])))continue;}
   int x=n.x+p.dx,y=n.y+p.dy;long t=id(p.b,x,y);if(t<0||done[t])continue;int f=far(p.b,x,y);nd.push_back({p.b,x,y,h.node,i});Q.push({c+p.c+f,-c-p.c,++cnt,(int)nd.size()-1,false});}}
 info[1]=pops;return -1;}
