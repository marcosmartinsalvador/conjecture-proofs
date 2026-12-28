// The same case distinction as chk4.c, written again as plainly as possible (no packed words, no tables of pairs, other loop test).
// A line is a vector of states with a border 3 at both ends; a rule is an array R[l][c][r], -1 = not chosen yet, 3 as a value = fire.
// Loop test: Brent's method (one remembered situation), so no list of earlier situations is kept.
// args: maxline part parts splitdepth order
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <utility>
using namespace std; typedef vector<int> Line; typedef long long ll;
int R[4][4][4], chosen=0, G, part, parts, SD, order_; ll blocks=0; map<int,ll> nodes; map<pair<int,int>,ll> good;
void start(int n);
void run(int n, Line x, ll t, Line old, ll steps, ll limit){
  for(;;){
    Line y(n+2,3); bool fire=false, work=false; int hole=-1;
    for(int i=1;i<=n;i++){ int v=R[x[i-1]][x[i]][x[i+1]]; y[i]=v; if(v==3) fire=true; else if(v>=0) work=true; else if(hole<0||order_==1) hole=i; }
    if(fire && work) return;                       // fires in part
    if(fire && t+1<2*n-2) return;                  // too early
    if(hole>0){
      if(chosen==SD && (blocks++)%parts!=part) return;
      int *e=&R[x[hole-1]][x[hole]][x[hole+1]]; nodes[n]++; chosen++;
      for(int v=0;v<4;v++){ *e=v; run(n,x,t,old,steps,limit); }
      *e=-1; chosen--; return; }
    if(fire){ good[make_pair(n,43-chosen)]++; if(n<G) start(n+1); return; }
    t++; if(y==old) return;                        // loop
    if(++steps==limit){ old=y; steps=0; limit*=2; }
    x=y; } }
void start(int n){ Line x(n+2,0); x[0]=x[n+1]=3; x[1]=1; run(n,x,0,x,0,1); }
int main(int c,char**a){ G=atoi(a[1]); part=atoi(a[2]); parts=atoi(a[3]); SD=atoi(a[4]); order_=atoi(a[5]);
  for(auto&p:R) for(auto&q:p) for(int&v:q) v=-1; R[0][0][0]=0; R[0][0][3]=0;
  start(2); ll s=0; for(auto&p:nodes) s+=p.second;
  printf("nodes %lld |",s); for(auto&p:nodes) printf(" %d:%lld",p.first,p.second); printf(" | good"); for(auto&p:good) printf(" %d,%d:%lld",p.first.first,p.first.second,p.second); printf("\n"); }
