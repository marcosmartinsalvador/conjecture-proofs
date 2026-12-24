// Tests the step with a hole: for d odd >= 5, t0 = 2^-d mod d (0 < t0 < d), builds a Q_d-decomposition of
// K_{2^d (t0+d)} minus K_{2^d t0} and checks every edge once and every block a cube.
// Levels: 0..t0-1 are the hole (x'), t0+s for s in Z_d are the new ones.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; mt19937 rng(1);
int d;
bool indep(const vector<u>&v){ u b[32]={0}; for(u x:v){ bool ok=false; for(int i=31;i>=0&&x;i--) if(x>>i&1){ if(b[i]) x^=b[i]; else {b[i]=x; ok=true; break;} } if(!ok) return false; } return true; }
bool part(vector<u> S,vector<vector<u>>&P){ int N=S.size(); if(N%d) {puts("size not 0 mod d"); return false;} int k=N/d; P.assign(k,{}); if(!k) return true; shuffle(S.begin(),S.end(),rng);
  unordered_map<u,int> where;
  for(u s:S){ map<u,u> par; deque<u> q{ s }; par[s]=0; bool done=false;
    while(!q.empty()&&!done){ u x=q.front(); q.pop_front(); int off=rng()%k;
      for(int jj=0;jj<k&&!done;jj++){ int j=(jj+off)%k; auto it=where.find(x); if(it!=where.end()&&it->second==j) continue; auto&Q=P[j];
        if((int)Q.size()<d){ auto R=Q; R.push_back(x); if(indep(R)){ u cur=x; int to=j; while(true){ int from=where.count(cur)?where[cur]:-1; if(from>=0){auto&F=P[from]; F.erase(find(F.begin(),F.end(),cur));} P[to].push_back(cur); where[cur]=to; if(cur==s) break; to=from; cur=par[cur]; } done=true; break; } }
        for(size_t i=0;i<Q.size();i++){ u y=Q[i]; if(par.count(y)) continue; auto R=Q; R[i]=x; if(indep(R)){ par[y]=x; q.push_back(y);} } } }
    if(!done) return false; } return true; }
int main(int c_,char**v){ d=atoi(v[1]); long N=1L<<d; int r=N%d,c=d-r; int t0=1; while((long)t0*r%d!=1) t0++; int t=t0+d; long n=N*t; int inv2=(d+1)/2;
  printf("d=%d r=%d t0=%d n=%ld hole=%ld\n",d,r,t0,n,N*t0);
  vector<u> all; for(u x=1;x<N;x++) all.push_back(x); all.resize(all.size()-(N-1)%d); vector<vector<u>> D; if(!part(all,D)||(int)D.size()<d){puts("no D");return 1;}
  vector<bool> E(n*(n-1)/2,false); long cnt=0, cubes=0;
  // a block: Cayley graph on F_2^d x F_2^k with d independent vectors (vector, label); lab[] = level of each label
  auto block=[&](const vector<pair<u,u>>&b,const vector<int>&lab){ int L=lab.size(); vector<bool> seen(N*L,false); { vector<u> w; for(auto&p:b) w.push_back(p.first|p.second*N); if((int)w.size()!=d||!indep(w)){puts("block not independent");exit(1);} }
    for(long s=0;s<N*L;s++) if(!seen[s]){ cubes++; vector<long> V(N); for(u z=0;z<N;z++){ long x=s; for(int i=0;i<d;i++) if(z>>i&1) x^=b[i].first|b[i].second*N; if(seen[x]){puts("repeat");exit(1);} seen[x]=true; V[z]=(x&(N-1))+N*lab[x>>d]; }
      auto W=V; sort(W.begin(),W.end()); if(unique(W.begin(),W.end())!=W.end()){puts("BAD vertex twice");exit(1);}
      for(u z=0;z<N;z++) for(int i=0;i<d;i++) if(!(z>>i&1)){ long a=V[z],e=V[z|1u<<i]; if(a<e)swap(a,e); if(a<N*t0){puts("BAD edge in the hole");exit(1);} long id=a*(a-1)/2+e; if(E[id]){puts("BAD edge twice");exit(1);} E[id]=true; cnt++; } } };
  map<pair<int,int>,set<u>> used; auto use=[&](int p,int q,u x){ if(p>q)swap(p,q); if(!used[{p,q}].insert(x).second){puts("class twice");exit(1);} };
  auto md=[&](long a){return (int)(((a%d)+d)%d);};
  for(int x=0;x<t0;x++) for(int s=0;s<d;s++) if(s!=x){ int y=md(2*x-s); int X=x,S=t0+s,C=t0+x,Y=t0+y; vector<pair<u,u>> b; for(int i=0;i<d;i++){ u w=D[y][i]; if(i<r){ b.push_back({w,1}); use(X,S,w); use(C,Y,w);} else { b.push_back({w,2}); use(X,C,w); use(S,Y,w);} } block(b,{X,S,C,Y}); }
  int maxA=0; vector<int> pure(d,0);
  for(int p=0;p<d;p++) for(int q=p+1;q<d;q++){ int m=md((long)(p+q)*inv2); int load=r*((p<t0)+(q<t0)-2*(m<t0)); int a=md(load-r); vector<pair<u,u>> b; for(int i=0;i<d;i++){ u w=D[m][i]; if(i<a){ b.push_back({w,0}); use(t0+p,t0+p,w); use(t0+q,t0+q,w);} else { b.push_back({w,1}); use(t0+p,t0+q,w);} } pure[p]+=a; pure[q]+=a; block(b,{t0+p,t0+q}); }
  for(int p=0;p<d;p++) printf("%d ",pure[p]); puts("= pure classes used at the new levels");
  int minmixed=1<<30,minpure=1<<30;
  for(int q=t0;q<t;q++) for(int p=0;p<=q;p++){ auto&U=used[{p,q}]; vector<u> S; if(p==q){ for(u x=1;x<N;x++) if(!U.count(x)) S.push_back(x); vector<vector<u>> P; if(!part(S,P)){printf("pure rest fails at %d\n",p);return 1;} minpure=min(minpure,(int)S.size()); for(auto&B:P){ vector<pair<u,u>> b; for(u w:B) b.push_back({w,0}); block(b,{p}); } }
    else { if(U.empty()){puts("nothing used");return 1;} u w0=*U.begin(); for(u x=0;x<N;x++) if(!U.count(x)) S.push_back(x^w0); vector<vector<u>> P; if(!part(S,P)){printf("mixed rest fails at %d %d (%zu)\n",p,q,S.size());return 1;} minmixed=min(minmixed,(int)S.size()); for(auto&B:P){ vector<pair<u,u>> b; for(u w:B) b.push_back({w^w0,1}); block(b,{p,q}); } } }
  long want=n*(n-1)/2-(N*t0)*(N*t0-1)/2; printf("least rest: pure %d mixed %d; %ld cubes, %ld edges once, wanted %ld: %s\n",minpure,minmixed,cubes,cnt,want,cnt==want?"OK":"FAIL"); }
