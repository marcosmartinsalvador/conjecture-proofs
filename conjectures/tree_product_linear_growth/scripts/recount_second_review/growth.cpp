// Part A items 4 and 7. Usage: growth n M mode [nsample] ; mode = all | sample
// BFS from sources; for each source v: max over r=1..ecc of |B(v,r)|/r.
// From every base source x, checks (G1): d(x,y)=|x-y| for every base y and the rung formula
// d(x,w)=min(i+|a-x|, |A|-i+|b-x|) for every rung vertex w. From rung sources, checks the
// rung formula against every base vertex.
#include "gnm.h"
#include <omp.h>
#include <random>
#include <set>
int main(int argc,char**argv){
  int n=atoi(argv[1]), M=atoi(argv[2]); std::string mode=argv[3]; long nsamp = argc>4?atol(argv[4]):0;
  GNM G(n,M);
  std::vector<int> src;
  if(mode=="all"){ for(ll v=0;v<G.V;v++) src.push_back(v); }
  else {
    std::set<ll> ss; std::mt19937_64 rng(12345);
    // special sources: ends and rung points of atoms of generation >= n-2; if there are more
    // than 600 such atoms, all of generation >= n-1 plus a random subset of the rest (cap 600)
    std::vector<char> pick(G.atoms.size(),0); { std::vector<int> cand; for(size_t i=0;i<G.atoms.size();i++){ if(G.atoms[i].gen>=std::max(0,n-1)) pick[i]=1; else if(G.atoms[i].gen>=std::max(0,n-2)) cand.push_back(i);}
      std::shuffle(cand.begin(),cand.end(),rng); long np=0; for(char c:pick) np+=c; for(int c:cand){ if(np>=600) break; pick[c]=1; np++; }
      if(np>600){ std::vector<int> all; for(size_t i=0;i<pick.size();i++) if(pick[i]&&G.atoms[i].gen<n) all.push_back(i); std::shuffle(all.begin(),all.end(),rng); for(size_t i=600;i<all.size();i++) pick[all[i]]=0; } }
    for(auto&A:G.atoms){ if(pick[&A-&G.atoms[0]]){ ss.insert(A.a); ss.insert(A.b);
        ll len=A.b-A.a; ll st=G.rungStart[&A-&G.atoms[0]];
        for(ll i: {1LL,2LL,len/4,len/2,len-1}) if(i>=1&&i<len) ss.insert(st+i-1); } }
    for(long i=0;i<nsamp/2;i++) ss.insert(rng()%(G.S+1));
    for(long i=0;i<nsamp/2;i++) ss.insert(G.S+1+rng()%(G.V-G.S-1));
    src.assign(ss.begin(),ss.end());
  }
  int T=omp_get_max_threads();
  double best=0, bestBase=0, bestRung=0; ll bv=-1,br=0, bbv=-1,bbr=0, brv=-1,brr=0; ll g1fail=0, g1checked=0;
  #pragma omp parallel
  {
    std::vector<int> dist(G.V,-1); std::vector<int> q(G.V); std::vector<ll> layer;
    double lb=0,lbB=0,lbR=0; ll lv=-1,lr=0,lbv=-1,lbr=0,lrv=-1,lrr=0, lf=0, lc=0;
    #pragma omp for schedule(dynamic,16)
    for(size_t si=0;si<src.size();si++){
      int v=src[si]; ll h=0,t=0; q[t++]=v; dist[v]=0;
      while(h<t){ int x=q[h++]; for(ll p=G.off[x];p<G.off[x+1];p++){int y=G.adj[p]; if(dist[y]<0){dist[y]=dist[x]+1;q[t++]=y;}}}
      int ecc=dist[q[t-1]]; layer.assign(ecc+1,0); for(ll i=0;i<t;i++) layer[dist[q[i]]]++;
      ll cum=layer[0]; double mb=0; ll mr=0;
      for(int r=1;r<=ecc;r++){ cum+=layer[r]; double ra=(double)cum/r; if(ra>mb){mb=ra;mr=r;} }
      if(mb>lb){lb=mb;lv=v;lr=mr;}
      if(G.isBase(v)){ if(mb>lbB){lbB=mb;lbv=v;lbr=mr;}
        for(ll y=0;y<=G.S;y++){ lc++; if(dist[y]!=std::llabs(y-v)) lf++; }
        for(ll w=G.S+1;w<G.V;w++){ auto&A=G.atoms[G.rungAtom[w-G.S-1]]; ll i=G.rungPos[w-G.S-1];
          ll f=std::min(i+std::llabs(A.a-v), (A.b-A.a)-i+std::llabs(A.b-v)); lc++; if(dist[w]!=f) lf++; }
      } else { if(mb>lbR){lbR=mb;lrv=v;lrr=mr;}
        auto&A=G.atoms[G.rungAtom[v-G.S-1]]; ll i=G.rungPos[v-G.S-1];
        for(ll y=0;y<=G.S;y++){ ll f=std::min(i+std::llabs(A.a-y),(A.b-A.a)-i+std::llabs(A.b-y)); lc++; if(dist[y]!=f) lf++; }
      }
      for(ll i=0;i<t;i++) dist[q[i]]=-1;
    }
    #pragma omp critical
    { if(lb>best){best=lb;bv=lv;br=lr;} if(lbB>bestBase){bestBase=lbB;bbv=lbv;bbr=lbr;} if(lbR>bestRung){bestRung=lbR;brv=lrv;brr=lrr;} g1fail+=lf; g1checked+=lc; }
  }
  auto desc=[&](ll v){ char buf[200]; if(G.isBase(v)) snprintf(buf,200,"base x=%lld",v); else { int A=G.rungAtom[v-G.S-1]; snprintf(buf,200,"rung of atom gen %d [%lld,%lld] at i=%lld",G.atoms[A].gen,G.atoms[A].a,G.atoms[A].b,G.rungPos[v-G.S-1]); } return std::string(buf); };
  printf("GROWTH n=%d M=%d V=%lld mode=%s sources=%zu threads=%d\n",n,M,G.V,mode.c_str(),src.size(),T);
  printf("  max |B(v,r)|/r = %.4f at %s, r=%lld\n",best,desc(bv).c_str(),br);
  printf("  base vertices: max %.4f (bound 21) at %s r=%lld\n",bestBase,desc(bbv).c_str(),bbr);
  printf("  rung vertices: max %.4f (bound 45) at %s r=%lld\n",bestRung,desc(brv).c_str(),brr);
  printf("  G1 distance checks: %lld pairs, %lld failures\n",g1checked,g1fail);
  return 0;
}
