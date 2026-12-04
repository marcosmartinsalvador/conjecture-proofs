// Part D tester: reads tree-partitions written by partgen.py and tests the facts of PROOF.md
// sections 3 and 4 on them. Usage: tptest file1 [file2 ...]
#include "gnm.h"
#include <fstream>
#include <sstream>
#include <string>
#include <map>
#include <set>
#include <random>
#include <deque>
#include <cmath>

struct Stat { ll n=0, fail=0; std::string first; };
std::map<std::string,Stat> ST;
void rec(const std::string&name,bool ok,const std::string&where){ auto&s=ST[name]; s.n++; if(!ok){ if(!s.fail) s.first=where; s.fail++; } }
ll cnt_inst=0, cnt_part=0, cnt_atoms=0, cnt_paths=0, cnt_intervals=0, cnt_lambda=0, cnt_skip0=0, cnt_clusters=0;
double minSlack1=1e18, minSlack2=1e18; std::string whereSlack1, whereSlack2;

// Mutation hooks (for checking that the detectors fire), via environment variable MUT:
//  MUT=g      -> T3 compared with g-1          MUT=step1 -> Step-1 bounds divided by 10
//  MUT=rev    -> pi numbered from the far end  MUT=phi   -> base vertex 1 moved to a far node
//  MUT=eta    -> Step 2 with eta s replaced by eta s/2 and without the 2s term
int main(int argc,char**argv){
  std::string MUT = getenv("MUT")?getenv("MUT"):"";
  std::map<std::pair<int,int>,GNM*> cache;
  std::mt19937_64 rng(777);
  for(int fi=1;fi<argc;fi++){
    std::ifstream in(argv[fi]); std::string line; std::getline(in,line);
    int n,M; std::string kind; { std::istringstream ss(line); ss>>n>>M; std::getline(ss,kind); }
    if(!cache.count({n,M})){ cache[{n,M}]=new GNM(n,M); cnt_inst++; }
    GNM&G=*cache[{n,M}];
    ll nn; in>>nn; ll ne; in>>ne; std::vector<std::vector<int>> T(nn);
    std::set<std::pair<ll,ll>> TE;
    for(ll i=0;i<ne;i++){ ll x,y; in>>x>>y; T[x].push_back(y); T[y].push_back(x); TE.insert({std::min(x,y),std::max(x,y)}); }
    std::vector<int> phi(G.V); for(ll v=0;v<G.V;v++) in>>phi[v];
    std::string F=std::string(argv[fi]);
    if(MUT=="phi"){ int far=0; for(ll t=0;t<nn;t++) if(std::abs(t-phi[1])>2 && !TE.count({std::min<ll>(t,phi[1]),std::max<ll>(t,phi[1])})) {far=t;} phi[1]=far; }
    cnt_part++;
    // validity
    bool valid = (ne==nn-1) && (ll)TE.size()==ne;
    { std::vector<char> seen(nn,0); std::vector<int> st{0}; seen[0]=1; ll c=1; while(!st.empty()){int x=st.back();st.pop_back(); for(int y:T[x]) if(!seen[y]){seen[y]=1;c++;st.push_back(y);} } valid = valid && c==nn; }
    for(auto&e:G.edges){ int a=phi[e.first], b=phi[e.second]; if(a!=b && !TE.count({std::min(a,b),std::max(a,b)})) valid=false; }
    rec("validity (tree, edges respected)", valid, F);
    if(!valid){ printf("INVALID %s\n",F.c_str()); continue; }
    std::vector<ll> bag(nn,0); for(ll v=0;v<G.V;v++) bag[phi[v]]++;
    ll g=*std::max_element(bag.begin(),bag.end());
    // all-pairs tree BFS (counts only) -> f_T ; distances kept per node for later use
    std::vector<std::vector<int>> dT(nn);
    std::vector<ll> fT(1,1); ll diam=0;
    for(ll t=0;t<nn;t++){
      std::vector<int> d(nn,-1); std::deque<int> q{(int)t}; d[t]=0; while(!q.empty()){int x=q.front();q.pop_front(); for(int y:T[x]) if(d[y]<0){d[y]=d[x]+1;q.push_back(y);} }
      int ecc=*std::max_element(d.begin(),d.end()); diam=std::max<ll>(diam,ecc);
      std::vector<ll> c(ecc+1,0), cv(ecc+1,0); for(ll x=0;x<nn;x++){ c[d[x]]++; cv[d[x]]+=bag[x]; }
      if((ll)fT.size()<ecc+1) fT.resize(ecc+1,0);
      ll cum=0, cumv=0; for(int r=0;r<=ecc;r++){ cum+=c[r]; cumv+=cv[r]; fT[r]=std::max(fT[r],cum); }
      dT[t]=d;
    }
    for(size_t r=1;r<fT.size();r++) fT[r]=std::max(fT[r],fT[r-1]);
    auto f_T=[&](ll r)->ll{ return r<(ll)fT.size()? fT[r] : nn; };
    ll hf=fT.size()>1?fT[1]:1, hr=1; for(ll r=1;r<(ll)fT.size();r++) if(fT[r]*hr>hf*r){hf=fT[r];hr=r;}  // h = hf/hr
    // T2: for each node t, m>=1: #v with d_T(phi v,t)<=m <= K m = g*h*m
    { bool ok=true; for(ll t=0;t<nn&&ok;t++){ std::vector<ll> cv(diam+2,0); for(ll x=0;x<nn;x++) cv[dT[t][x]]+=bag[x];
        ll cum=cv[0]; for(ll m=1;m<=diam;m++){ cum+=cv[m]; if(cum*hr>g*hf*m) ok=false; } } rec("T2",ok,F); }
    // T1: all pairs
    { bool ok=true; std::vector<int> d(G.V);
      for(ll u=0;u<G.V && ok;u++){ std::fill(d.begin(),d.end(),-1); std::vector<int> q; q.push_back(u); d[u]=0;
        for(size_t h=0;h<q.size();h++){int x=q[h]; for(ll p=G.off[x];p<G.off[x+1];p++){int y=G.adj[p]; if(d[y]<0){d[y]=d[x]+1;q.push_back(y);}}}
        for(ll v=0;v<G.V;v++) if(dT[phi[u]][phi[v]]>d[v]){ ok=false; break; } }
      rec("T1 (all pairs)",ok,F); }
    // tree path helper
    auto tpath=[&](int x,int y){ std::vector<int> P{x}; int c=x; while(c!=y){ for(int z:T[c]) if(dT[y][z]==dT[y][c]-1){c=z;break;} P.push_back(c);} return P; };
    // T3
    std::vector<std::vector<int>> PA(G.atoms.size()); ll T3max=0;
    { std::vector<ll> on(nn,0); for(size_t A=0;A<G.atoms.size();A++){ PA[A]=tpath(phi[G.atoms[A].a],phi[G.atoms[A].b]); for(int t:PA[A]) on[t]++; }
      ll mx=*std::max_element(on.begin(),on.end()); T3max=mx; rec("T3 (node on P_A for <= g atoms)", mx<=g-(MUT=="g"?1:0), F+" max="+std::to_string(mx)+" g="+std::to_string(g)); }
    // per atom of gen >= 1 and paths pi
    for(size_t Ai=0;Ai<G.atoms.size();Ai++){ auto&A=G.atoms[Ai]; if(A.gen<1) continue; cnt_atoms++;
      auto&P=PA[Ai]; ll LP=P.size()-1;
      if(LP<1){ cnt_skip0++; continue; }
      std::vector<std::pair<ll,ll>> subs{{0,LP}};
      for(int k=0;k<4;k++){ ll i=rng()%(LP+1), j=rng()%(LP+1); if(i==j) continue; if(i>j) std::swap(i,j); subs.push_back({i,j}); }
      if(LP>=2) subs.push_back({LP-1,LP});
      for(auto [pi0,pi1]: subs){ cnt_paths++;
        std::vector<int> pi(P.begin()+pi0,P.begin()+pi1+1); ll L=pi.size()-1;
        if(MUT=="rev") std::reverse(pi.begin(),pi.end());
        char wbuf[400]; snprintf(wbuf,400,"%s atom#%zu [%lld,%lld] gen %d pi=P_A[%lld..%lld]",F.c_str(),Ai,A.a,A.b,A.gen,pi0,pi1); std::string W(wbuf);
        std::vector<int> idx(nn,-1); for(ll i=0;i<=L;i++) idx[pi[i]]=i;
        auto isPiEdge=[&](int x,int y)->ll{ if(idx[x]<0||idx[y]<0) return -1; if(std::abs(idx[x]-idx[y])==1) return std::min(idx[x],idx[y]); return -1; };
        // proj and dist via BFS not using pi edges
        std::vector<int> proj(nn,-1), dd(nn,-1); std::deque<int> q;
        for(ll i=0;i<=L;i++){ proj[pi[i]]=i; dd[pi[i]]=0; q.push_back(pi[i]); }
        while(!q.empty()){int x=q.front();q.pop_front(); for(int y:T[x]){ if(isPiEdge(x,y)>=0) continue; if(proj[y]<0){proj[y]=proj[x];dd[y]=dd[x]+1;q.push_back(y);} else if(proj[y]!=proj[x]) { rec("T4 components disjoint",false,W);} } }
        { bool ok=true; for(ll t=0;t<nn;t++) if(proj[t]<0) ok=false; rec("T4 proj defined",ok,W); }
        // nearest node check
        if(L<=60){ bool ok=true; for(ll t=0;t<nn;t++){ int best=1<<30; for(ll i=0;i<=L;i++) best=std::min(best,dT[pi[i]][t]); if(dT[pi[proj[t]]][t]!=best || dd[t]!=best) ok=false;
              for(ll i=0;i<=L;i++) if(i!=proj[t] && dT[pi[i]][t]==best) ok=false; } rec("T4 proj = unique nearest node, d = dist to pi",ok,W); }
        // T4(i)
        { bool ok=true; for(ll t=0;t<nn;t++) for(int y:T[t]) if(proj[t]!=proj[y] && isPiEdge(t,y)<0) ok=false; rec("T4(i)",ok,W); }
        // T4(ii) sampled pairs
        { bool ok=true; for(int it=0;it<300;it++){ int y=rng()%nn, z=rng()%nn; auto Q=tpath(y,z); ll c=0; ll lo=std::min(proj[y],proj[z]), hi=std::max(proj[y],proj[z]);
            for(size_t k=0;k+1<Q.size();k++){ ll e=isPiEdge(Q[k],Q[k+1]); if(e>=0){ c++; if(e<lo||e>=hi) ok=false; } }
            if(c!=hi-lo) ok=false; } rec("T4(ii) (300 random node pairs)",ok,W); }
        // p, d on [a,b]
        ll a=A.a,b=A.b; ll len=b-a;
        std::vector<ll> p(len+1), d(len+1); for(ll x=0;x<=len;x++){ p[x]=proj[phi[a+x]]; d[x]=dd[phi[a+x]]; }
        rec("P0 p(a)=0, p(b)=|pi|", p[0]==0 && p[len]==L, W);
        { bool ok=true; for(ll x=0;x<len;x++){ if(std::llabs(p[x+1]-p[x])>1) ok=false; if(p[x+1]!=p[x] && (d[x]!=0||d[x+1]!=0)) ok=false; if(std::llabs(d[x+1]-d[x])>1) ok=false; } rec("P1",ok,W); }
        // P2
        ll s=G.s[A.gen-1];
        std::vector<ll> prog;
        { bool ok=true; for(int c:A.subs){ auto&B=G.atoms[c]; auto&PB=PA[c]; ll cnt=0; for(size_t k=0;k+1<PB.size();k++) if(isPiEdge(PB[k],PB[k+1])>=0) cnt++;
            ll pr=std::llabs(p[B.b-a]-p[B.a-a]); prog.push_back(pr); if(pr!=cnt) ok=false; } rec("P2",ok,W); }
        // P3 tiles
        { bool ok=true; ll x=0; while(x<=len){ if(d[x]==0){x++;continue;} ll y=x; while(y+1<=len && d[y+1]>0) y++;
            ll sz=y-x+1; if(sz==len+1) ok=false; for(ll z=x;z<=y;z++){ if(p[z]!=p[x]) ok=false; if(d[z]>sz) ok=false; } x=y+1; }
          rec("P3",ok,W); }
        // Step 1, all intervals, lambda in [1, ceil(diam/2)+1]
        { ll Lam=(diam+1)/2+1; bool ok1=true, ok2=true; std::string f1,f2;
          std::vector<ll> cnt(Lam+1);
          for(ll l=0;l<=len;l++){ std::fill(cnt.begin(),cnt.end(),0); ll mn=p[l],mx=p[l];
            for(ll r=l;r<=len;r++){ mn=std::min(mn,p[r]); mx=std::max(mx,p[r]); for(ll lam=std::max<ll>(1,d[r]);lam<=Lam;lam++) cnt[lam]++;
              ll R=mx-mn; cnt_intervals++;
              for(ll lam=1;lam<=Lam;lam++){ cnt_lambda++;
                ll c=cnt[lam]; if(!c) continue;
                ll rhs1=g*f_T(2*lam)*((R+1+2*lam)/(2*lam+1)); if(MUT=="step1") rhs1/=10;
                if(c>rhs1 && ok1){ ok1=false; f1=W+" I=["+std::to_string(a+l)+","+std::to_string(a+r)+"] lam="+std::to_string(lam); }
                double sl=(double)rhs1/c; if(sl<minSlack1){minSlack1=sl; whereSlack1=W+" I=["+std::to_string(a+l)+","+std::to_string(a+r)+"] lam="+std::to_string(lam)+" count="+std::to_string(c)+" bound="+std::to_string(rhs1);}
                // K(R+2lam) with K=g*hf/hr
                if(c*hr*(MUT=="step1"?10:1)>g*hf*(R+2*lam) && ok2){ ok2=false; f2=W+" I=["+std::to_string(a+l)+","+std::to_string(a+r)+"] lam="+std::to_string(lam); }
                double sl2=(double)g*hf*(R+2*lam)/(c*hr); if(sl2<minSlack2){minSlack2=sl2; whereSlack2=W+" I=["+std::to_string(a+l)+","+std::to_string(a+r)+"] lam="+std::to_string(lam)+" count="+std::to_string(c)+" K="+std::to_string(g)+"*"+std::to_string(hf)+"/"+std::to_string(hr)+" R="+std::to_string(R);}
              } } }
          rec("Step1 (g f_T(2lam) ceil((R+1)/(2lam+1)))",ok1,f1); rec("Step1 (K(R+2lam), K=g*max f_T(r)/r)",ok2,f2); }
        // Step 2 on every cluster; Step 5 identity
        { ll etas=*std::max_element(prog.begin(),prog.end()); bool ok=true, okf=true; std::string fw;
          for(int j=0;j<=M;j++){ ll w=1LL<<j; for(ll m=1;m<=(G.N>>j);m++){ cnt_clusters++;
              ll i0=(m-1)*w, i1=m*w-1; ll L0=G.atoms[A.subs[i0]].a-a, R0=G.atoms[A.subs[i1]].b-a;
              ll mn=p[L0],mx=p[L0]; for(ll x=L0;x<=R0;x++){mn=std::min(mn,p[x]);mx=std::max(mx,p[x]);}
              ll Wc=0; for(ll i=i0;i<i1;i++){ ll gb=G.atoms[A.subs[i]].b-a, ga=G.atoms[A.subs[i+1]].a-a; for(ll x=gb;x<ga;x++) if(p[x+1]!=p[x]) Wc++; }
              ll sum=0; for(ll i=i0;i<=i1;i++) sum+=prog[i];
              if(!(mx-mn<=Wc+(MUT=="eta"?etas*w/2:etas*w+2*s))){ ok=false; if(fw.empty()) fw=W+" level "+std::to_string(j)+" m="+std::to_string(m); }
              if(!(mx-mn<=Wc+sum+2*s)) okf=false; } }
          rec("Step2 R(I)<=W(I)+eta s 2^j+2s (every cluster, eta=true max)",ok,fw);
          rec("Step2 finer: R(I)<=W(I)+sum_i|p(b_i)-p(a_i)|+2s",okf,W);
          // Step 5 bookkeeping: |pi| = p(b)-p(a) <= 2s + W(string) + sum prog
          ll Wc=0; for(size_t i=0;i+1<A.subs.size();i++){ ll gb=G.atoms[A.subs[i]].b-a, ga=G.atoms[A.subs[i+1]].a-a; for(ll x=gb;x<ga;x++) if(p[x+1]!=p[x]) Wc++; }
          ll sum=0; for(ll x:prog) sum+=x; rec("Step5 identity |pi|<=2s+W+sum progress",L<=2*s+Wc+sum,W); }
      }
    }
    printf("%s: kind=%s nodes=%lld width g=%lld h=%lld/%lld diam=%lld T3max=%lld\n",F.c_str(),kind.c_str(),nn,g,hf,hr,diam,T3max); fflush(stdout);
  }
  printf("\n=== SUMMARY: instances %lld, partitions %lld, atoms(gen>=1, counted per partition) %lld, of which with |P_A|=0 (no pi) %lld, paths pi %lld, intervals %lld, (interval,lambda) pairs %lld, clusters %lld\n",cnt_inst,cnt_part,cnt_atoms,cnt_skip0,cnt_paths,cnt_intervals,cnt_lambda,cnt_clusters);
  for(auto&kv:ST) printf("%-70s tested %8lld  violations %lld%s\n",kv.first.c_str(),kv.second.n,kv.second.fail,kv.second.fail?(" FIRST: "+kv.second.first).c_str():"");
  printf("tightest Step1 (first form) slack bound/count = %.4f at %s\n",minSlack1,whereSlack1.c_str());
  printf("tightest Step1 (K form) slack = %.4f at %s\n",minSlack2,whereSlack2.c_str());
}
