// input: n rows of adjacency (n chars) including base; argv: n type minlen maxcost K ; type 2: missing edge {0,2}; type 1: missing {0,1}
// output: up to K cheapest square cycles with >= minlen points, as their sets of non-base edges
#include <bits/stdc++.h>
using namespace std;
int n,ty,ml,K;unsigned long long A[64],B[64];int bestc;vector<pair<vector<int>,vector<int>>> res;int seq[70];int lim;long long nodes;
bool isb(int a,int b){return B[a]>>b&1;}
set<vector<int>> seen;vector<int> cur;
void rec(int L,unsigned long long used,int cost){
  if(++nodes>20000000000LL)return;
  int a=seq[L-2],b=seq[L-1];
  if(L>=ml&&L>=5){int s=seq[0],t=seq[1];if((A[b]>>s&1)&&(A[a]>>s&1)&&(A[b]>>t&1)){vector<int> e=cur;int c=cost;auto ad=[&](int p,int q){if(!isb(p,q)){c++;e.push_back(min(p,q)*64+max(p,q));}};ad(b,s);ad(a,s);ad(b,t);
     if(c<=lim){sort(e.begin(),e.end());if(seen.insert(e).second)res.push_back({e,vector<int>(seq,seq+L)});}}}
  unsigned long long X=A[a]&A[b]&~used;while(X){int c=__builtin_ctzll(X);X&=X-1;int na=!isb(a,c),nb=!isb(b,c);if(cost+na+nb>lim)continue;if(c<0)continue;
    if(na)cur.push_back(min(a,c)*64+max(a,c));if(nb)cur.push_back(min(b,c)*64+max(b,c));seq[L]=c;rec(L+1,used|1ull<<c,cost+na+nb);if(na)cur.pop_back();if(nb)cur.pop_back();}
}
int main(int ac,char**v){n=atoi(v[1]);ty=atoi(v[2]);ml=atoi(v[3]);int mc=atoi(v[4]);K=atoi(v[5]);
 for(int i=0;i<n;i++)for(int d=1;d<=2;d++){int j=(i+d)%n;if((i==0&&j==ty))continue;B[i]|=1ull<<j;B[j]|=1ull<<i;}
 string s;while(true){for(int i=0;i<n;i++){if(!(cin>>s))return 0;A[i]=0;for(int j=0;j<n;j++)if(s[j]=='1')A[i]|=1ull<<j;}
  res.clear();seen.clear();nodes=0;
  for(lim=mc;lim<=mc;lim++){
   for(int a=0;a<n;a++)for(int d:{1,n-1}){int b=(a+d)%n;if(!isb(a,b))continue;seq[0]=a;seq[1]=b;cur.clear();rec(2,1ull<<a|1ull<<b,0);if((int)res.size()>4*K)break;}
  }
  int k=min<int>(K,res.size());printf("%d\n",k);for(int i=0;i<k;i++){printf("%zu",res[i].first.size());for(int e:res[i].first)printf(" %d %d",e/64,e%64);printf(" %zu",res[i].second.size());for(int x:res[i].second)printf(" %d",x);puts("");}
  fflush(stdout);}
}
