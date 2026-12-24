
// Independent check. A boundary type = multiset of six subsets M_0..M_5 of the k open ends (M_i = ends used by matching i), every end in exactly two of them,
// |M_i| = n mod 2 (n = number of patch vertices). Switch on {i,j}: the ends in exactly one of M_i,M_j are joined in pairs by the outside (any pairing), any union of pairs may be exchanged.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned long long u64; typedef array<uint16_t,6> T;
int n,k,ne; vector<array<int,2>> E; vector<int> endv; // edges among 0..n-1, endv[e]=vertex of end e
static inline u64 key(T t){ sort(t.begin(),t.end()); u64 r=0; for(int i=0;i<6;i++) r=r<<10|t[i]; return r;}
static inline T unkey(u64 r){T t; for(int i=5;i>=0;i--){t[i]=r&1023; r>>=10;} return t;}
struct H{ vector<u64> K; vector<int> V; u64 m; void init(size_t N){ size_t c=1; while(c<2*N+4)c<<=1; K.assign(c,~0ull); V.assign(c,-1); m=c-1;}
 static u64 h(u64 x){x^=x>>31; x*=0x9E3779B97F4A7C15ull; x^=x>>29; x*=0xBF58476D1CE4E5B9ull; x^=x>>32; return x;}
 void put(u64 x,int v){u64 i=h(x)&m; while(K[i]!=~0ull&&K[i]!=x) i=(i+1)&m; K[i]=x;V[i]=v;}
 int get(u64 x)const{u64 i=h(x)&m; while(K[i]!=~0ull){if(K[i]==x)return V[i]; i=(i+1)&m;} return -1;} };
// realizable types of a graph with open ends
set<u64> realiz(int n,const vector<array<int,2>>&E,const vector<int>&endv){
  int k=endv.size(), m=E.size()+k; vector<vector<int>> inc(n); for(size_t e=0;e<E.size();e++){inc[E[e][0]].push_back(e);inc[E[e][1]].push_back(e);} for(int e=0;e<k;e++) inc[endv[e]].push_back(E.size()+e);
  for(auto&v:inc) if(v.size()!=3){fprintf(stderr,"not cubic\n");exit(1);}
  // vertex order: greedy by number of already labelled edges
  vector<int> ord; vector<char> done(n,0), lab(m,0); for(int s=0;s<n;s++){int b=-1,bc=-1; for(int v=0;v<n;v++) if(!done[v]){int c=0; for(int e:inc[v]) c+=lab[e]; if(c>bc){bc=c;b=v;}} done[b]=1; ord.push_back(b); for(int e:inc[b]) lab[e]=1;}
  vector<int> L(m,0); set<u64> R; vector<int> P; for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)P.push_back(1<<i|1<<j);
  function<void(int)> go=[&](int s){ if(s==n){T t; t.fill(0); for(int e=0;e<k;e++) for(int i=0;i<6;i++) if(L[E.size()+e]>>i&1) t[i]|=1<<e; R.insert(key(t)); return;}
    int v=ord[s]; auto&I=inc[v]; int used=0; vector<int> fr; for(int e:I){ if(L[e]){ if(used&L[e])return; used|=L[e];} else fr.push_back(e);} int rem=63^used;
    if(fr.empty()){ if(rem==0) go(s+1); return;}
    if(fr.size()==1){ L[fr[0]]=rem; go(s+1); L[fr[0]]=0; return;}
    if(fr.size()==2){ for(int a:P) if((a&rem)==a){L[fr[0]]=a;L[fr[1]]=rem^a; go(s+1);} L[fr[0]]=L[fr[1]]=0; return;}
    if(s==0){L[fr[0]]=3;L[fr[1]]=12;L[fr[2]]=48; go(1); L[fr[0]]=L[fr[1]]=L[fr[2]]=0; return;}
    for(int a:P) for(int b:P) if(!(a&b)){L[fr[0]]=a;L[fr[1]]=b;L[fr[2]]=63^a^b; go(s+1);} L[fr[0]]=L[fr[1]]=L[fr[2]]=0; };
  go(0); return R; }

set<u64> realizG(int n,int k,const vector<array<int,2>>&All){ vector<array<int,2>> E; vector<int> ev; vector<int> idx; vector<array<int,2>> J; vector<int> who;
  for(auto&e:All){int p=e[0],q=e[1]; if(p>=n&&q>=n) J.push_back({p-n,q-n}); else if(p>=n){ev.push_back(q);who.push_back(p-n);} else if(q>=n){ev.push_back(p);who.push_back(q-n);} else E.push_back(e);}
  set<u64> R0; if(n) R0=realiz(n,E,ev); else R0.insert(key(T{0,0,0,0,0,0})); set<u64> R; for(u64 x:R0){T t=unkey(x),s; s.fill(0); for(int i=0;i<6;i++) for(size_t e=0;e<who.size();e++) if(t[i]>>e&1) s[i]|=1<<who[e]; vector<T> c={s}; for(auto&j:J){vector<T> d; for(auto&u:c) for(int a=0;a<6;a++) for(int b=a+1;b<6;b++){T w=u; w[a]|=1<<j[0]|1<<j[1]; w[b]|=1<<j[0]|1<<j[1]; d.push_back(w);} c.swap(d);} for(auto&u:c) R.insert(key(u));} return R; }
vector<vector<u64>> PM(11); // PM[m]: for every pairing of m points, 64-bit mask of compatible even subsets not containing point m-1 (index S)
map<int,int> dummy; vector<vector<int>> sub(11);
int main(int argc,char**argv){ int maxr=argc>2?atoi(argv[2]):100; 
  while(scanf("%d %d %d",&n,&k,&ne)==3){ E.assign(ne,{0,0}); for(auto&e:E) scanf("%d %d",&e[0],&e[1]); endv.assign(k,0); for(auto&v:endv) scanf("%d",&v);
  for(int m=2;m<=8;m+=2){ sub[m].clear(); PM[m].clear(); vector<int> ix(1<<m,-1); for(int s=0;s<(1<<(m-1));s++) if(__builtin_popcount(s)%2==0){ix[s]=sub[m].size(); sub[m].push_back(s);}
    vector<int> pr; function<void(int)> rec=[&](int left){ if(!left){u64 M=0; int q=pr.size(); for(int c=0;c<(1<<q);c++){int s=0; for(int i=0;i<q;i++) if(c>>i&1) s|=pr[i]; if(ix[s]>=0) M|=1ull<<ix[s];} PM[m].push_back(M); return;} int a=__builtin_ctz(left); int r=left&(left-1); for(int b=0;b<m;b++) if(r>>b&1){pr.push_back(1<<a|1<<b); rec(r&~(1<<b)); pr.pop_back();} }; rec((1<<m)-1); }
  // all types
  vector<u64> cur={key(T{0,0,0,0,0,0})}; for(int e=0;e<k;e++){ vector<u64> nx; for(u64 x:cur){T t=unkey(x); if(e==k-1){ int w=0; for(int i=0;i<6;i++) if((__builtin_popcount(t[i])^n)&1) w|=1<<i; if(__builtin_popcount(w)!=2) continue; for(int i=0;i<6;i++) if(w>>i&1) t[i]|=1<<e; nx.push_back(key(t)); }
       else for(int i=0;i<6;i++) for(int j=i+1;j<6;j++){T s=t; s[i]|=1<<e; s[j]|=1<<e; nx.push_back(key(s));} } sort(nx.begin(),nx.end()); nx.erase(unique(nx.begin(),nx.end()),nx.end()); cur.swap(nx);} 
  size_t N=cur.size(); H h; h.init(N); for(size_t i=0;i<N;i++) h.put(cur[i],i);
  vector<int> rd(N,-1); auto R=realiz(n,E,endv); for(u64 x:R){int i=h.get(x); if(i<0){fprintf(stderr,"type missing\n");return 1;} rd[i]=0;}
  printf("n=%d k=%d types=%zu realizable=%zu",n,k,N,R.size()); fflush(stdout);
  size_t bad=N-R.size(); int r=0; while(bad&&r<maxr){ r++; vector<int> newg; 
    #pragma omp parallel
    { vector<int> loc; 
    #pragma omp for schedule(dynamic,2000)
    for(size_t q=0;q<N;q++) if(rd[q]<0){ T t=unkey(cur[q]); bool ok=false; for(int i=0;i<6&&!ok;i++) for(int j=i+1;j<6&&!ok;j++){ if(t[i]==t[j]) continue; int D=t[i]^t[j]; int pos[10],m=0; for(int e=0;e<k;e++) if(D>>e&1) pos[m++]=e; u64 G=0; auto&sb=sub[m]; for(size_t z=1;z<sb.size();z++){int S=0; for(int b=0;b<m;b++) if(sb[z]>>b&1) S|=1<<pos[b]; T s=t; s[i]^=S; s[j]^=S; int g=h.get(key(s)); if(g<0){fprintf(stderr,"missing\n");exit(1);} if(rd[g]>=0) G|=1ull<<z;} if(!G) continue; bool all=true; for(u64 M:PM[m]) if(!(M&G)){all=false;break;} if(all) ok=true; } if(ok) loc.push_back(q);} 
    #pragma omp critical
    newg.insert(newg.end(),loc.begin(),loc.end()); }
    for(int q:newg) rd[q]=r; printf(" | %zu",newg.size()); fflush(stdout); if(newg.empty()) break; bad-=newg.size(); }
  printf(" || left %zu\n",bad); 

  // strong passes: three disjoint colour pairs at once
  if(argc>3&&bad){ int PMc[15][6],np=0; for(int b=1;b<6;b++){ vector<int> o; for(int i=1;i<6;i++) if(i!=b) o.push_back(i); int sp[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}}; for(auto&s:sp){int*q=PMc[np++]; q[0]=0;q[1]=b;for(int z=0;z<4;z++)q[2+z]=o[s[z]];} }
   vector<vector<vector<int>>> PP(1<<k); for(int D=0;D<(1<<k);D++) if(__builtin_popcount(D)%2==0){ vector<int> pr; function<void(int)> rec=[&](int left){ if(!left){ vector<int> u; int q=pr.size(); for(int c=0;c<(q?1<<(q-1):1);c++){int s=0; for(int i=0;i<q-1;i++) if(c>>i&1) s|=pr[i]; u.push_back(s);} PP[D].push_back(u); return;} int a=__builtin_ctz(left); int r=left&(left-1); for(int b=0;b<k;b++) if(r>>b&1){pr.push_back(1<<a|1<<b); rec(r&~(1<<b)); pr.pop_back();} }; rec(D); }
   printf("\n strong:"); while(bad&&r<200){ r++; vector<int> ng; 
   #pragma omp parallel
   { vector<int> loc; vector<char> memo;
   #pragma omp for schedule(dynamic,64)
   for(size_t q=0;q<N;q++) if(rd[q]<0){ T t=unkey(cur[q]); bool ok=false; 
      for(int c=0;c<15&&!ok;c++){ int*C=PMc[c]; int D[3]; for(int z=0;z<3;z++) D[z]=t[C[2*z]]^t[C[2*z+1]]; unordered_map<int,char> memo; 
         auto gd=[&](int a,int b,int d){int K=a|b<<k|d<<(2*k); auto it=memo.find(K); if(it!=memo.end())return (bool)it->second; T s=t; s[C[0]]^=a;s[C[1]]^=a;s[C[2]]^=b;s[C[3]]^=b;s[C[4]]^=d;s[C[5]]^=d; int g=h.get(key(s)); bool x=g>=0&&rd[g]>=0; memo[K]=x; return x;};
         bool all=true; for(auto&u:PP[D[0]]){ for(auto&v:PP[D[1]]){ for(auto&w:PP[D[2]]){ bool g=false; for(int a:u){for(int b:v){for(int d:w) if(gd(a,b,d)){g=true;break;} if(g)break;} if(g)break;} if(!g){all=false;break;} } if(!all)break;} if(!all)break;} ok=all; }
      if(ok) loc.push_back(q);} 
   #pragma omp critical
   ng.insert(ng.end(),loc.begin(),loc.end()); }
   for(int q:ng) rd[q]=r; printf(" | %zu",ng.size()); fflush(stdout); if(ng.empty()) break; bad-=ng.size(); }
   printf(" || left %zu\n",bad); }
  if(argc>4){ FILE*f=fopen(argv[4],"wb"); fwrite(cur.data(),8,N,f); fwrite(rd.data(),4,N,f); fclose(f);} 
  int ng; scanf("%d",&ng); for(int g=0;g<ng;g++){ int nn,me; scanf("%d %d",&nn,&me); vector<array<int,2>> A(me); for(auto&e:A) scanf("%d %d",&e[0],&e[1]); auto R2=realizG(nn,k,A); map<int,int> hist; for(u64 x:R2){int q=h.get(x); hist[q<0?-9:rd[q]]++;} printf("start %d types %zu :",g,R2.size()); for(auto&p:hist) printf(" %d:%d",p.first,p.second); printf("\n"); }
  fflush(stdout);} }
