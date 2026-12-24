// Test of each step of the proof on random digraphs (opposite arcs and chords allowed), any path partition P, any k from 1 to 4.
// Long path: at least k vertices. Big path: at least k + 2. Side arc: into a big path, not at its first vertex, not from the vertex just before.
// A* = maximal acyclic set of arcs without side arcs that contains the arcs of P; H = A* + the side arcs u->v for which A* has no path from v to u.
// Checked: H has no cycle unless a cycle of D has side arcs into two big paths; the labels exist unless P is not k-optimal;
// the k sets are disjoint and stable, and meet every path min(|p|, k) times.
// Compile with g++ -O2. Arguments: seconds, seed, largest number of vertices (at most 15).
#include <bits/stdc++.h>
using namespace std; mt19937_64 R; typedef unsigned U; int n,k; 
int main(int c,char**A){ double secs=atof(A[1]); R.seed(atoi(A[2])); int nmax=atoi(A[3]); long inst=0,cyc=0,cycok=0,good=0,infe=0,opt=0; auto t0=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){ n=2+R()%(nmax-1); k=1+R()%4; vector<vector<int>> P; int nx[16],pv[16],pid[16]; fill(nx,nx+16,-1);fill(pv,pv+16,-1); int cur=0; while(cur<n){int L=1+R()%(R()%2?n:3); L=min(L,n-cur); vector<int>p; for(int i=0;i<L;i++){pid[cur]=P.size();p.push_back(cur++);} P.push_back(p);} for(auto&p:P)for(size_t i=0;i+1<p.size();i++)nx[p[i]]=p[i+1],pv[p[i+1]]=p[i];
  U D[16]={0}; double de=(R()%1000)/1000.0*0.5; for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&(nx[i]==j||(R()%1000)/1000.0<de))D[i]|=1u<<j; inst++;
  auto lng=[&](int v){return (int)P[pid[v]].size()>=k;}; auto big=[&](int v){return (int)P[pid[v]].size()>=k+2;}; auto side=[&](int u,int v){return big(v)&&pv[v]>=0&&pv[v]!=u;};
  auto reach=[&](U*h,int s){U r=1u<<s;bool ch=true;while(ch){ch=false;for(int i=0;i<n;i++)if(r>>i&1&&(h[i]&~r)){r|=h[i];ch=true;}}return r;};
  U As[16]; vector<pair<int,int>> e; for(int i=0;i<n;i++){As[i]=nx[i]>=0?1u<<nx[i]:0; for(int j=0;j<n;j++)if(D[i]>>j&1&&nx[i]!=j&&!side(i,j))e.push_back({i,j});} shuffle(e.begin(),e.end(),R); for(auto&q:e)if(!(reach(As,q.second)>>q.first&1))As[q.first]|=1u<<q.second;
  U H[16]; copy(As,As+16,H); for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(D[i]>>j&1&&side(i,j)&&!(reach(As,j)>>i&1))H[i]|=1u<<j;
  bool acy=true; for(int i=0;i<n&&acy;i++)for(int j=0;j<n;j++)if(H[i]>>j&1&&(reach(H,j)>>i&1)){acy=false;break;}
  if(!acy){ cyc++; // there must be a simple cycle of D with side arcs into two long paths: search
    bool found=false; vector<int> st; function<void(int,U,int,bool)> dfs=[&](int v,U used,int pp,bool two){ if(found)return; for(int w=0;w<n;w++)if(D[v]>>w&1){ int p2=pp; bool t2=two; if(side(v,w)){ if(pp<0)p2=pid[w]; else if(pp!=pid[w])t2=true; } if(w==st[0]){ if(t2){found=true;return;} } else if(!(used>>w&1)&&w>st[0]){ st.push_back(w); dfs(w,used|1u<<w,p2,t2); st.pop_back(); } } }; for(int s=0;s<n&&!found;s++){st={s};dfs(s,1u<<s,-1,false);} if(found)cycok++; else {puts("CYCLE CLAIM FAILS");return 1;} continue; }
  int a[16]={0},b[16]; for(int i=0;i<n;i++)b[i]=lng(i)?0:1; for(auto&p:P)if((int)p.size()>=k)b[p[0]]=k; bool ch=true,inf=false; while(ch&&!inf){ch=false; for(int v=0;v<n;v++){int na=a[v]; for(int w=0;w<n;w++)if(H[v]>>w&1&&!(lng(v)&&nx[v]==w))na=max(na,b[w]); if(lng(v))na=max(na,b[v]-1); if(na>a[v]){a[v]=na;ch=true;} if(lng(v)){ if(nx[v]>=0){if(b[nx[v]]<a[v]){b[nx[v]]=a[v];ch=true;}} else if(a[v]>0)inf=true; } else if(b[v]<a[v]+1){b[v]=a[v]+1;ch=true;if(b[v]>k)inf=true;} }}
  // best family value in D: max sum(|Q|-k) by DP: covering order-free; use dp over subsets of max path structure
  if(inf||R()%20==0){ static vector<int> dp; int N=1<<n; // hp[S] = set of end vertices of hamiltonian paths of S
    vector<U> hp(N,0); for(int i=0;i<n;i++)hp[1<<i]=1u<<i; for(int S=1;S<N;S++)for(int v=0;v<n;v++)if(hp[S]>>v&1)for(U w=D[v]&~S;w;w&=w-1){int z=__builtin_ctz(w);hp[S|1<<z]|=1u<<z;} dp.assign(N,0); for(int S=1;S<N;S++){int lo=__builtin_ctz(S); dp[S]=dp[S&~(1<<lo)]; for(int T=S;T;T=(T-1)&S)if(T>>lo&1&&hp[T])dp[S]=max(dp[S],dp[S&~T]+__builtin_popcount(T)-k);} int f=0; for(auto&p:P)f+=max(0,(int)p.size()-k); bool isopt=dp[N-1]==f; if(inf&&isopt){puts("INFEASIBLE BUT OPTIMAL");return 1;} if(isopt)opt++; }
  if(inf){infe++;continue;}
  int cl[16]; fill(cl,cl+16,0); for(int v=0;v<n;v++)if(!lng(v))cl[v]=b[v]; for(auto&p:P)if((int)p.size()>=k)for(int q=1;q<=k;q++){int l=-1; for(int v:p)if(b[v]>=q)l=v; if(l<0||cl[l]){puts("CLASS FAIL");return 1;} cl[l]=q;} for(auto&p:P)if((int)p.size()<k){U s=0; for(int v:p){ if(cl[v]<1||cl[v]>k||(s>>cl[v]&1)){puts("SHORT FAIL");return 1;} s|=1u<<cl[v];}}
  for(int u=0;u<n;u++)for(int w=0;w<n;w++)if(D[u]>>w&1&&cl[u]&&cl[u]==cl[w]){puts("CONFLICT");return 1;} good++; }
 printf("instances %ld; H has a cycle %ld (all with a cycle of D that has side arcs into two big paths: %ld); labels infeasible %ld (P never optimal); good sets %ld (checked optimal: %ld)\n",inst,cyc,cycok,infe,good,opt); }
