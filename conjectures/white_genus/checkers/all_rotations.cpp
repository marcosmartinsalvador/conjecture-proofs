// Exhaustive mirror of conjectures/white_genus/Statement.lean on the smallest sizes.
// For every rotation system of K_{l,m,n} (all cyclic orders at every vertex) it counts the orbits
// of next(u,v) = (v, rot_v(u)) and compares the least genus, from V + F + 2g = E + 2, with
// W = ((l-2)*(m+n-2)+3)/4 (truncated subtraction, as in Lean) and with the exact ceiling.
// Build: g++ -O2 -o all_rotations all_rotations.cpp   Usage: all_rotations l m n [l m n ...]
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int main(int c,char**a){ int bad=0;
 for(int q=1;q+2<c;q+=3){ int l=atoi(a[q]),m=atoi(a[q+1]),n=atoi(a[q+2]),V=l+m+n;
  vector<int> part(V); for(int i=0;i<V;i++) part[i]= i<l?0: i<l+m?1:2;
  vector<vector<int>> nb(V); for(int v=0;v<V;v++) for(int u=0;u<V;u++) if(part[u]!=part[v]) nb[v].push_back(u);
  int E=l*m+l*n+m*n;
  // all cyclic orders at each vertex: fix the first neighbour, permute the others
  vector<vector<vector<int>>> rots(V);
  for(int v=0;v<V;v++){ vector<int> p=nb[v]; do{ vector<int> r(V,-1); int d=p.size(); for(int i=0;i<d;i++) r[p[i]]=p[(i+1)%d]; rots[v].push_back(r);}while(next_permutation(p.begin()+1,p.end())); }
  vector<int> id(V,0); long long total=0; int best=-1; bool parity=true;
  vector<char> seen(V*V);
  while(true){ total++; fill(seen.begin(),seen.end(),0); int F=0;
   for(int u=0;u<V;u++) for(int v:nb[u]) if(!seen[u*V+v]){ F++; int x=u,y=v; while(!seen[x*V+y]){ seen[x*V+y]=1; int z=rots[y][id[y]][x]; x=y;y=z; } }
   if((E+2-V-F)&1) parity=false; if(F>best) best=F;
   int k=0; while(k<V && ++id[k]==(int)rots[k].size()) id[k++]=0; if(k==V) break; }
  int g=(E+2-V-best)/2, A=l>=2?l-2:0, B=m+n>=2?m+n-2:0, W=(A*B+3)/4;
  int x=(l-2)*(m+n-2), ce= x>=0?(x+3)/4:-((-x)/4);
  bool ok=parity&&g==W&&W==ce; if(!ok) bad++;
  printf("K_{%d,%d,%d}: %lld rotation systems, most faces %d, least genus %d, W %d, ceiling %d  %s\n",l,m,n,total,best,g,W,ce,ok?"ok":"DIFFERENT"); fflush(stdout);
 } printf("%s\n",bad?"SOME DIFFER":"all agree"); return bad!=0; }
