// Recount for the second review: G_{n,M} of PROOF.md section 1, built from the definitions only.
#pragma once
#include <cstdint>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
typedef long long ll;

struct Atom { ll a, b; int gen; int parent; std::vector<int> subs; };

struct GNM {
  int n, M; ll N, rho;
  std::vector<ll> s;            // s_gamma
  std::vector<Atom> atoms;      // all atoms of all generations 0..n
  ll S;                         // s_n = number of base edges; base vertices 0..S
  // graph
  ll V; std::vector<ll> off; std::vector<int> adj;
  std::vector<int> rungAtom;    // for vertex id > S: atom index
  std::vector<ll> rungPos;      // for vertex id > S: position i along Q_A from a (1..|A|-1)
  std::vector<ll> rungStart;    // per atom: id of first internal rung vertex
  std::vector<std::pair<ll,ll>> edges;

  static int v2(ll i){ int v=0; while(!(i&1)){i>>=1;v++;} return v; }

  int build(int gen, ll o, int parent){
    int id = atoms.size();
    atoms.push_back(Atom{o, o + s[gen], gen, parent, {}});
    if(gen==0) return id;
    ll sg = s[gen-1];
    ll x = o + sg;               // left padding: s_{gen-1} edges
    std::vector<int> subs;
    for(ll i=1;i<=N;i++){
      int c = build(gen-1, x, id);
      subs.push_back(c);
      x += sg;
      if(i<N){
        ll gap = (sg >> 0) * (1LL<<v2(i));
        if(gap % M){ fprintf(stderr,"gap not divisible\n"); exit(1);}  // check divisibility
        gap /= M;
        x += gap;
      }
    }
    x += sg;                     // right padding
    if(x != o + s[gen]){ fprintf(stderr,"LENGTH MISMATCH gen %d: %lld vs %lld\n",gen,x-o,s[gen]); exit(2);}
    atoms[id].subs = subs;
    return id;
  }

  GNM(int n_, int M_): n(n_), M(M_) {
    N = 1LL<<M; rho = 3*N/2+2;
    s.resize(n+1); s[0]=M; for(int g=1;g<=n;g++) s[g]=s[g-1]*rho;
    S = s[n];
    build(n, 0, -1);
    // graph: base path + rungs
    V = S+1;
    rungStart.resize(atoms.size());
    for(size_t A=0;A<atoms.size();A++){ rungStart[A]=V; V += atoms[A].b-atoms[A].a-1; }
    rungAtom.assign(V-(S+1),-1); rungPos.assign(V-(S+1),0);
    edges.reserve(V+atoms.size());
    for(ll x=0;x<S;x++) edges.push_back({x,x+1});
    for(size_t A=0;A<atoms.size();A++){
      ll len = atoms[A].b-atoms[A].a; ll prev = atoms[A].a;
      for(ll i=1;i<len;i++){ ll w=rungStart[A]+i-1; rungAtom[w-S-1]=A; rungPos[w-S-1]=i; edges.push_back({prev,w}); prev=w; }
      edges.push_back({prev, atoms[A].b});
    }
    std::vector<ll> deg(V,0);
    for(auto&e:edges){deg[e.first]++;deg[e.second]++;}
    off.assign(V+1,0); for(ll v=0;v<V;v++) off[v+1]=off[v]+deg[v];
    adj.resize(off[V]); std::vector<ll> pos(off.begin(),off.end()-1);
    for(auto&e:edges){adj[pos[e.first]++]=e.second; adj[pos[e.second]++]=e.first;}
  }
  bool isBase(ll v) const { return v<=S; }
};
