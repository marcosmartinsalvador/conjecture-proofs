// Part A items 1,2,3,5,6,8 for one (n,M). Usage: facts n M
#include "gnm.h"
#include <map>
#include <set>
#include <unordered_set>
#include <queue>
#include <string>
int FAIL=0;
#define CHECK(c, ...) do{ if(!(c)){ FAIL++; printf("FAIL: "); printf(__VA_ARGS__); printf("\n"); } }while(0)

int main(int argc,char**argv){
  int n=atoi(argv[1]), M=atoi(argv[2]);
  GNM G(n,M);
  printf("instance n=%d M=%d N=%lld rho=%lld S=s_n=%lld V=%lld E=%zu atoms=%zu\n",n,M,G.N,G.rho,G.S,G.V,G.edges.size(),G.atoms.size());
  // 1. recursion s_{g+1} = s_g (3N/2+2); atoms per generation; |V|,|E|; degree; connected; no repeated edges
  for(int g=0;g<n;g++) CHECK(2*G.s[g+1]==G.s[g]*(3*G.N+4),"s recursion g=%d",g);
  std::vector<ll> cnt(n+1,0); for(auto&A:G.atoms) cnt[A.gen]++;
  for(int g=0;g<=n;g++){ ll e=1; for(int i=0;i<n-g;i++) e*=G.N; CHECK(cnt[g]==e,"atoms of gen %d: %lld vs %lld",g,cnt[g],e); CHECK(G.s[g]%M==0,"s_%d not multiple of M",g);}
  for(auto&A:G.atoms) CHECK(A.b-A.a==G.s[A.gen],"atom length");
  ll Vf=G.S+1, Ef=G.S; for(int g=0;g<=n;g++){ Vf+=cnt[g]*(G.s[g]-1); Ef+=cnt[g]*G.s[g]; }
  CHECK(Vf==G.V,"V formula"); CHECK(Ef==(ll)G.edges.size(),"E formula");
  int maxdeg=0; for(ll v=0;v<G.V;v++) maxdeg=std::max<ll>(maxdeg,G.off[v+1]-G.off[v]);
  CHECK(maxdeg==3 || (maxdeg<=3), "maxdeg %d",maxdeg);
  { std::set<std::pair<ll,ll>> es; ll rep=0, loops=0; for(auto e:G.edges){ if(e.first==e.second) loops++; auto k=std::minmax(e.first,e.second); if(!es.insert({k.first,k.second}).second) rep++; }
    CHECK(rep==0&&loops==0,"repeated edges %lld loops %lld",rep,loops); }
  { std::vector<char> seen(G.V,0); std::vector<ll> st{0}; seen[0]=1; ll c=1; while(!st.empty()){ll v=st.back();st.pop_back(); for(ll p=G.off[v];p<G.off[v+1];p++){int w=G.adj[p]; if(!seen[w]){seen[w]=1;c++;st.push_back(w);}}}
    CHECK(c==G.V,"not connected"); }
  printf("[1] s-recursion ok? counts per gen:"); for(int g=0;g<=n;g++) printf(" %lld",cnt[g]); printf("; V=%lld E=%zu maxdeg=%d\n",G.V,G.edges.size(),maxdeg);
  // 2. ends distinct base vertices
  { std::vector<ll> ends; for(auto&A:G.atoms){ends.push_back(A.a);ends.push_back(A.b);} std::sort(ends.begin(),ends.end());
    ll dup=0; for(size_t i=1;i<ends.size();i++) if(ends[i]==ends[i-1]) dup++;
    CHECK(dup==0,"duplicate ends %lld",dup); CHECK(ends.front()>=0&&ends.back()<=G.S,"ends out of base");
    printf("[2] ends: %zu ends, duplicates %lld\n",ends.size(),dup); }
  // laminar
  { ll bad=0; for(auto&A:G.atoms) for(int c:A.subs){ auto&B=G.atoms[c]; if(!(A.a<B.a && B.b<A.b)) bad++; }
    for(auto&A:G.atoms) for(size_t i=1;i<A.subs.size();i++) if(!(G.atoms[A.subs[i-1]].b<G.atoms[A.subs[i]].a)) bad++;
    CHECK(bad==0,"laminar/order %lld",bad); }
  // coverage: sum of sub-atoms = N s_{g-1} < 2/3 |A|
  for(auto&A:G.atoms) if(A.gen>=1){ ll sum=0; for(int c:A.subs) sum+=G.atoms[c].b-G.atoms[c].a; CHECK(sum==G.N*G.s[A.gen-1] && 3*sum<2*(A.b-A.a),"coverage"); }
  // 3. clusters
  { ll nclus=0; for(auto&A:G.atoms) if(A.gen>=1){
      ll s=G.s[A.gen-1];
      for(int j=0;j<=M;j++){ ll w=1LL<<j;
        for(ll m=1;m<=(G.N>>j);m++){
          ll L=G.atoms[A.subs[(m-1)*w]].a, R=G.atoms[A.subs[m*w-1]].b; nclus++;
          // c_j * 2M == 2^j s (2M+j)
          CHECK((R-L)*2*M == w*s*(2*M+j),"cluster length j=%d",j);
          CHECK((R-L)>=w*s && 2*(R-L)<=3*w*s,"cluster range");
          std::vector<ll> lev(j+1,0);
          for(ll i=(m-1)*w+1;i<=m*w-1;i++){ int v=GNM::v2(i); // boundary i is between B_i and B_{i+1} (1-based)
            ll gl=G.atoms[A.subs[i]].a-G.atoms[A.subs[i-1]].b;
            CHECK(gl*M==(1LL<<v)*s,"gap length level %d",v);
            CHECK(v<j,"gap level %d >= j %d",v,j); lev[v]++; }
          for(int Lv=0;Lv<j;Lv++) CHECK(lev[Lv]==(1LL<<(j-Lv-1)),"gap count level %d in cluster j %d",Lv,j);
        }
      }
    }
    printf("[3] clusters checked: %lld (every level j=0..M of every atom of gen>=1)\n",nclus); }
  // 5. G2. Exact: max over intervals with left end = some atom's left end and right end = some atom's right end
  //    (any W can be shrunk to the hull of the atoms it contains without changing the sum).
  { std::vector<std::pair<ll,ll>> at; for(auto&A:G.atoms) at.push_back({A.a,A.b});
    std::vector<ll> L, Rr; for(auto&p:at){L.push_back(p.first);Rr.push_back(p.second);} std::sort(L.begin(),L.end()); std::sort(Rr.begin(),Rr.end());
    // atoms sorted by right end
    std::vector<std::pair<ll,ll>> byR=at; std::sort(byR.begin(),byR.end(),[](auto&x,auto&y){return x.second<y.second;});
    double best=0; ll bl=0,br=0; ll bsum=0,blen=1; ll viol=0;
    long double work=(long double)L.size()*byR.size();
    if(work<6e9){
      for(ll a: L){ ll sum=0; for(auto&p:byR){ if(p.second<=a) continue; if(p.first>=a) sum+=p.second-p.first; ll len=p.second-a;
          if(sum>3*len) viol++;
          if(sum*blen>bsum*len){bsum=sum;blen=len;bl=a;br=p.second;} } }
      printf("[5] G2 exact over all %zu x %zu atom-end intervals: max ratio %lld/%lld = %.6f at [%lld,%lld]; violations %lld\n",L.size(),byR.size(),bsum,blen,(double)bsum/blen,bl,br,viol);
      CHECK(viol==0,"G2 violated");
    } else printf("[5] G2 atom-end pairs not run (too many)\n");
    // all intervals literally, small instances
    if(G.S<=40000){
      std::vector<ll> atomEndingAt(G.S+1,-1); for(auto&p:at) atomEndingAt[p.second]=p.first;
      ll v2=0; ll bs=0,bln=1;
      for(ll a=0;a<=G.S;a++){ ll sum=0; for(ll b=a+1;b<=G.S;b++){ ll st=atomEndingAt[b]; if(st>=a) sum+=b-st; if(sum>3*(b-a)) v2++; if(sum*bln>bs*(b-a)){bs=sum;bln=b-a;} } }
      printf("[5b] G2 all %lld intervals literally: max ratio %.6f, violations %lld\n",(G.S+1)*G.S/2,(double)bs/bln,v2);
      CHECK(v2==0,"G2 all-intervals violated");
    } else printf("[5b] G2 all intervals literally: not run (S too large)\n");
  }
  // 6. G3
  { std::vector<std::pair<ll,ll>> ends; for(auto&A:G.atoms){ends.push_back({A.a,A.b-A.a});ends.push_back({A.b,A.b-A.a});}
    std::sort(ends.begin(),ends.end());
    auto maxwin=[&](ll r, ll&where)->ll{ std::vector<ll> e; for(auto&p:ends) if(p.second>=r) e.push_back(p.first);
      ll best=0; size_t j=0; for(size_t i=0;i<e.size();i++){ if(j<i)j=i; while(j+1<e.size() && e[j+1]-e[i]<=2*r) j++; if((ll)(j-i+1)>best){best=j-i+1;where=e[i];} } return best; };
    ll worst=0, wr=0, ww=0;
    for(int g=0;g<=n;g++){ ll w; ll c=maxwin(G.s[g],w); if(c>worst){worst=c;wr=G.s[g];ww=w;} }
    printf("[6] G3 at the critical radii r=s_0..s_n (exact for all r): max count %lld at r=%lld window starting %lld\n",worst,wr,ww);
    CHECK(worst<=6,"G3 violated");
    if((double)G.S*ends.size()<3e9){ ll w2=0,r2=0,x2=0; for(ll r=1;r<=G.S+1;r++){ ll w; ll c=maxwin(r,w); if(c>w2){w2=c;r2=r;x2=w;} }
      printf("[6b] G3 brute force all r=1..S+1: max count %lld at r=%lld x=%lld\n",w2,r2,x2); CHECK(w2<=6,"G3b violated"); }
    else printf("[6b] G3 brute force over all r: not run\n");
  }
  // 8. series-parallel reduction (small instances)
  if(G.V<=60000){
    std::vector<std::map<ll,int>> ad(G.V); for(auto e:G.edges){ ad[e.first][e.second]++; ad[e.second][e.first]++; }
    std::vector<char> alive(G.V,1); ll nalive=G.V;
    std::vector<ll> q; for(ll v=0;v<G.V;v++) q.push_back(v);
    while(!q.empty()){ ll v=q.back(); q.pop_back(); if(!alive[v]) continue;
      // merge parallel edges: represent by multiplicity -> set to 1
      for(auto&kv:ad[v]) if(kv.second>1){ kv.second=1; ad[kv.first][v]=1; }
      if(nalive<=2) break;
      if(ad[v].size()==1){ ll w=ad[v].begin()->first; ad[w].erase(v); ad[v].clear(); alive[v]=0; nalive--; q.push_back(w); }
      else if(ad[v].size()==2){ auto it=ad[v].begin(); ll x=it->first; ++it; ll y=it->first;
        ad[x].erase(v); ad[y].erase(v); ad[v].clear(); alive[v]=0; nalive--; ad[x][y]++; ad[y][x]++; q.push_back(x); q.push_back(y); }
      else if(ad[v].size()==0 && nalive>1){ /* isolated */ }
    }
    ll edgesLeft=0; for(ll v=0;v<G.V;v++) if(alive[v]) edgesLeft+=ad[v].size();
    printf("[8] series-parallel reduction: %lld vertices, %lld edge-ends left -> %s\n",nalive,edgesLeft,(nalive==2&&edgesLeft==2)?"REDUCES TO K2 (treewidth<=2)":"does not reduce");
    CHECK(nalive==2&&edgesLeft==2,"SP reduction failed");
  } else printf("[8] series-parallel reduction: not run (V too large)\n");
  printf("RESULT n=%d M=%d failures=%d\n",n,M,FAIL);
  return FAIL?1:0;
}
