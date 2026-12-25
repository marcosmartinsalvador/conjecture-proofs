// dist : length of the shortest way of corridors, turns, joints and shifts between two ports when nothing is in the way (used by router.py as a guide)
// stdin: R goal n, then n lines a b dx dy cost (part from state a to state b, a state = 2*kind + phase/4) ; stdout: 16 tables (2R+1)^2 of 16 bit numbers, row by row
#include <bits/stdc++.h>
using namespace std;
int main(){int R,g,n;cin>>R>>g>>n;struct E{int a,b,dx,dy,c;};vector<vector<E>> in(16);for(int i=0;i<n;i++){E e;cin>>e.a>>e.b>>e.dx>>e.dy>>e.c;in[e.b].push_back(e);}
 int N=2*R+1;vector<uint16_t> D((size_t)16*N*N,65535);vector<vector<int>> B(4000);auto id=[&](int a,int x,int y){return (a*N+y+R)*N+x+R;};D[id(g,0,0)]=0;B[0].push_back(id(g,0,0));
 for(int c=0;c<3900;c++)for(size_t i=0;i<B[c].size();i++){int s=B[c][i];if(D[s]!=c)continue;int x=s%N-R,y=s/N%N-R,a=s/N/N;for(auto&e:in[a]){int X=x-e.dx,Y=y-e.dy;if(abs(X)>R||abs(Y)>R)continue;int t=id(e.a,X,Y),d=c+e.c;if(d<D[t]&&d<3900){D[t]=d;B[d].push_back(t);}}}
 fwrite(D.data(),2,D.size(),stdout);}
