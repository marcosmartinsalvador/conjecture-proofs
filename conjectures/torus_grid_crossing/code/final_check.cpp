// Independent exact check. For each (a,b) in Z_m x Z_n, each x in 1..m-2, y in 2..n-1 (and optional reflections), build the K33 subdivision:
// branch p=(0,0) q=(0,1) s=(1,1) t=(1,0) u=(0,y) w=(-x,1), sides {p,s,u},{q,t,w}; count for every pair of independent edges on non-adjacent paths.
#include <bits/stdc++.h>
using namespace std; typedef pair<int,int> P;
int main(int c,char**v){int m=atoi(v[1]),n=atoi(v[2]);int N=m*n;
 auto id=[&](P a){return ((a.first%m+m)%m)*n+((a.second%n+n)%n);};
 auto edge=[&](P a,P b){ // red edge (i,j)-(i+1,j): 2*id ; blue 2*id+1
   int A=id(a),B=id(b);int ai=A/n,aj=A%n,bi=B/n,bj=B%n;
   if(aj==bj){ if((ai+1)%m==bi) return 2*A; if((bi+1)%m==ai) return 2*B; }
   if(ai==bi){ if((aj+1)%n==bj) return 2*A+1; if((bj+1)%n==aj) return 2*B+1; }
   fprintf(stderr,"not an edge\n");exit(1);};
 auto ends=[&](int e){int A=e/2,i=A/n,j=A%n;return e%2?P(A,i*n+(j+1)%n):P(A,((i+1)%m)*n+j);};
 auto walk=[&](vector<P> k){vector<P>o{k[0]};for(size_t r=1;r<k.size();r++){while(o.back()!=k[r]){P z=o.back();if(z.first!=k[r].first)z.first+=(k[r].first>z.first?1:-1);else z.second+=(k[r].second>z.second?1:-1);o.push_back(z);}}return o;};
 int ne=2*N;long mx[3][4]={};
 vector<vector<int>> cov(4,vector<int>(ne*ne,0));
 for(int refl=0;refl<4;refl++)for(int a=0;a<m;a++)for(int b=0;b<n;b++)for(int x=1;x<=m-2;x++)for(int y=2;y<=n-1;y++){
  auto T=[&](P z){int i=z.first,j=z.second;if(refl&1)i=-i;if(refl&2)j=-j;return P(i+a,j+b);};
  // K33 paths, names p0 s1 u2 | q0 t1 w2
  vector<P> pt[3][3];
  pt[0][0]=walk({{0,0},{0,1}}); pt[0][1]=walk({{0,0},{1,0}}); pt[0][2]=walk({{0,0},{-x,0},{-x,1}});
  pt[1][0]=walk({{1,1},{0,1}}); pt[1][1]=walk({{1,1},{1,0}}); pt[1][2]=walk({{1,1},{m-x,1}});
  pt[2][0]=walk({{0,y},{0,1}}); pt[2][1]=walk({{0,y},{1,y},{1,n}}); pt[2][2]=walk({{0,y},{-x,y},{-x,1}});
  vector<int> E[3][3];set<int> inner;int B[2][3];size_t cnt=0;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){auto&w=pt[i][j];for(auto&z:w)z=T(z);
    if(j==0)B[0][i]=id(w[0]);else if(B[0][i]!=id(w[0])){puts("bad branch");return 1;}
    if(i==0)B[1][j]=id(w.back());else if(B[1][j]!=id(w.back())){puts("bad branch2");return 1;}
    for(size_t k=1;k<w.size();k++)E[i][j].push_back(edge(w[k-1],w[k]));
    for(size_t k=1;k+1<w.size();k++){inner.insert(id(w[k]));cnt++;}}
  set<int> br;for(auto&q:B)for(int z:q)br.insert(z);
  if(br.size()!=6||inner.size()!=cnt){puts("not a subdivision");return 1;}for(int z:br)if(inner.count(z)){puts("branch on path");return 1;}
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=i+1;k<3;k++)for(int l=0;l<3;l++)if(l!=j)for(int e:E[i][j])for(int f:E[k][l]){
    P p=ends(e),q=ends(f);if(p.first==q.first||p.first==q.second||p.second==q.first||p.second==q.second){puts("adjacent!");return 1;}
    cov[refl][min(e,f)*ne+max(e,f)]++;}
 }
 long all=0;for(int k=0;k<ne*ne;k++){long s=0;for(int r=0;r<4;r++){s+=cov[r][k];mx[0][r]=max(mx[0][r],(long)cov[r][k]);}all=max(all,s);}
 long copies=(long)m*n*(m-2)*(n-2);
 printf("%d %d: copies per reflection %ld, max coverage per reflection %ld %ld %ld %ld, sum of 4: %ld; m(n-2)=%d n(m-2)=%d; bound %.4f target %d %s\n",m,n,copies,mx[0][0],mx[0][1],mx[0][2],mx[0][3],all,m*(n-2),n*(m-2),4.0*copies/all,(min(m,n)-2)*max(m,n),4*copies==all*(long)((min(m,n)-2)*max(m,n))?"EXACT":"no");
}
