// Independent checker for G_{n,M}: claims C1-C5, C7.
// Build: g++ -O2 -fopenmp -o gcheck gcheck.cpp
// Run:   ./gcheck n M [mode] [nrandom] [mingen]  (sample mode: ends/rung points only of atoms of generation >= mingen)   mode = full (all centres) | sample
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef long long ll;

int n, M; ll N, rho; vector<ll> sg;
struct Atom { ll a, b; int gen; vector<int> sub; };
vector<Atom> atoms;
int vval(ll i){ int c=0; while(i%2==0){i/=2;c++;} return c; }

ll build(int g, ll off){
  if(g==0){ atoms.push_back({off,off+sg[0],0,{}}); return off+sg[0]; }
  ll pos=off+sg[g-1]; vector<int> sub;
  for(ll i=1;i<=N;i++){
    pos=build(g-1,pos); sub.push_back((int)atoms.size()-1);
    if(i<N){ ll gap=(1LL<<vval(i))*sg[g-1]/M; if(gap<=0||(1LL<<vval(i))*sg[g-1]%M){printf("C1 FAIL gap not positive integer\n");} pos+=gap; }
  }
  pos+=sg[g-1];
  atoms.push_back({off,pos,g,sub});
  return pos;
}

int main(int argc,char**argv){
  n=atoi(argv[1]); M=atoi(argv[2]); string mode=argc>3?argv[3]:"full"; int nrand=argc>4?atoi(argv[4]):3000; int mingen=argc>5?atoi(argv[5]):0; setvbuf(stdout,NULL,_IONBF,0);
  N=1LL<<M; rho=3*N/2+2; sg.resize(n+1); sg[0]=M; for(int g=1;g<=n;g++) sg[g]=sg[g-1]*rho;
  ll S=build(n,0);
  printf("instance n=%d M=%d N=%lld rho=%lld s_n=%lld atoms=%zu\n",n,M,N,rho,sg[n],atoms.size());
  // ---- C1
  bool c1=true;
  if(S!=sg[n]){printf("C1 FAIL total length %lld != %lld\n",S,sg[n]);c1=false;}
  for(auto&A:atoms) if(A.b-A.a!=sg[A.gen]){c1=false;printf("C1 FAIL atom length\n");break;}
  vector<int> endOwner(S+1,-1), rightAt(S+1,-1);
  for(size_t k=0;k<atoms.size();k++){ for(ll e:{atoms[k].a,atoms[k].b}){ if(endOwner[e]!=-1){c1=false;printf("C1 FAIL shared end %lld\n",e);} endOwner[e]=k;} rightAt[atoms[k].b]=k; }
  // graph
  ll V=S+1; for(auto&A:atoms) V+=A.b-A.a-1;
  vector<array<int,4>> adj(V); vector<int> deg(V,0);
  vector<int> rAtom(V,-1); vector<ll> rPos(V,0);
  auto add=[&](ll u,ll v){ if(deg[u]>=4||deg[v]>=4){printf("C1 FAIL degree overflow\n");exit(1);} adj[u][deg[u]++]=v; adj[v][deg[v]++]=u; };
  for(ll x=0;x<S;x++) add(x,x+1);
  ll nxt=S+1;
  for(size_t k=0;k<atoms.size();k++){ ll L=atoms[k].b-atoms[k].a; ll prev=atoms[k].a;
    for(ll i=1;i<L;i++){ rAtom[nxt]=k; rPos[nxt]=i; add(prev,nxt); prev=nxt; nxt++; }
    add(prev,atoms[k].b); }
  int maxdeg=0; for(ll v=0;v<V;v++) maxdeg=max(maxdeg,deg[v]);
  if(maxdeg>3){c1=false;}
  printf("C1 %s: V=%lld E=%lld maxdeg=%d, all atom lengths = s_gamma, ends distinct\n",c1?"PASS":"FAIL",V,(ll)accumulate(deg.begin(),deg.end(),0LL)/2,maxdeg);
  // ---- C7 (every atom of gen>=1)
  bool c7=true; double maxcov=0; long nclus=0;
  for(auto&A:atoms) if(A.gen>=1){
    ll s=sg[A.gen-1]; auto&B=A.sub; ll gapTot=0;
    for(ll i=1;i<N;i++){ ll gl=atoms[B[i]].a-atoms[B[i-1]].b; if(gl!=(1LL<<vval(i))*s/M) c7=false; gapTot+=gl; }
    if(2*gapTot!=N*s) c7=false;
    if(!(3*N*s<2*(A.b-A.a))) c7=false; maxcov=max(maxcov,(double)(N*s)/(A.b-A.a));
    for(int j=0;j<=M;j++) for(ll m=1;m<=(N>>j);m++){
      ll lo=(m-1)*(1LL<<j)+1, hi=m*(1LL<<j); // 1-based
      ll len=atoms[B[hi-1]].b-atoms[B[lo-1]].a;
      if(2*M*len!=(1LL<<j)*s*(2*M+j)) {c7=false; printf("C7 FAIL c_j gen %d j %d\n",A.gen,j);}
      vector<ll> cnt(M+1,0);
      for(ll i=lo;i<hi;i++){ int L=vval(i); if(L>=j){c7=false;} cnt[L]++; if(atoms[B[i]].a-atoms[B[i-1]].b!=(1LL<<L)*s/M) c7=false; }
      for(int L=0;L<j;L++) if(cnt[L]!=(1LL<<(j-L-1))) {c7=false; printf("C7 FAIL count\n");}
      nclus++;
    }
  }
  printf("C7 %s: %ld clusters checked; max sub-atom coverage fraction %.6f (<2/3)\n",c7?"PASS":"FAIL",nclus,maxcov);
  // ---- C4 : G2
  {
    bool exh = S<=80000; double best=0; ll bx=0,by=0; bool ok=true; ll checked=0;
    if(exh){
      #pragma omp parallel
      { double lb=0; ll lx=0,ly=0; bool lok=true;
        #pragma omp for schedule(dynamic,64) nowait
        for(ll x=0;x<=S;x++){ ll sum=0; for(ll y=x;y<=S;y++){ int k=rightAt[y]; if(k>=0&&atoms[k].a>=x) sum+=y-atoms[k].a; if(sum>3*(y-x)) lok=false; if(y>x){double r=(double)sum/(y-x); if(r>lb){lb=r;lx=x;ly=y;}} } }
        #pragma omp critical
        { if(lb>best){best=lb;bx=lx;by=ly;} ok=ok&&lok; }
      }
      checked=(S+1)*(S+2)/2;
    } else {
      vector<int> ord(atoms.size()); iota(ord.begin(),ord.end(),0); sort(ord.begin(),ord.end(),[&](int p,int q){return atoms[p].b<atoms[q].b;});
      #pragma omp parallel
      { double lb=0; ll lx=0,ly=0; bool lok=true;
        #pragma omp for schedule(dynamic,16) nowait
        for(size_t t=0;t<atoms.size();t++){ ll x=atoms[t].a; ll sum=0; for(int k:ord){ if(atoms[k].b<=x) continue; if(atoms[k].a>=x) sum+=atoms[k].b-atoms[k].a; ll l=atoms[k].b-x; if(sum>3*l) lok=false; double r=(double)sum/l; if(r>lb){lb=r;lx=x;ly=atoms[k].b;} } }
        #pragma omp critical
        { if(lb>best){best=lb;bx=lx;by=ly;} ok=ok&&lok; }
      }
      checked=(ll)atoms.size()*atoms.size();
    }
    printf("C4 %s (%s, %lld intervals): max sum|A|/l = %.6f at W=[%lld,%lld]\n",ok?"PASS":"FAIL",exh?"exhaustive all intervals":"reduced: left end = atom left end, right end = atom right end",checked,best,bx,by);
  }
  // ---- C5 : G3
  {
    int worst=0; ll wr=0,wx=0; bool exhR = S<=20000;
    auto evalr=[&](ll r){ vector<ll> E; for(auto&A:atoms) if(A.b-A.a>=r){E.push_back(A.a);E.push_back(A.b);} sort(E.begin(),E.end());
      size_t j=0; int best=0; ll bx=0; for(size_t i=0;i<E.size();i++){ while(E[i]-E[j]>2*r) j++; int c=i-j+1; if(c>best){best=c;bx=E[j];} } return make_pair(best,bx); };
    vector<ll> rs; if(exhR){ for(ll r=1;r<=S;r++) rs.push_back(r);} else { for(int g=0;g<=n;g++){ rs.push_back(sg[g]); rs.push_back(sg[g]-1); if(g) rs.push_back(sg[g-1]+1);} }
    for(ll r:rs){ auto p=evalr(r); if(p.first>worst){worst=p.first;wr=r;wx=p.second;} }
    printf("C5 %s (%s): max #(A,e) pairs = %d at r=%lld, window starting %lld\n",worst<=6?"PASS":"FAIL",exhR?"all r=1..s_n":"r in {s_g, s_g-1, s_{g-1}+1} (sufficient: endpoint set constant on (s_{g-1},s_g], windows grow with r)",worst,wr,wx);
  }
  // ---- C2/C3 BFS
  vector<ll> centres;
  if(mode=="full"){ for(ll v=0;v<V;v++) centres.push_back(v);} else {
    for(auto&A:atoms) if(A.gen>=mingen){ centres.push_back(A.a); centres.push_back(A.b); }
    // rung points: map atom->first internal vertex id
    vector<ll> firstInt(atoms.size(),-1); for(ll v=S+1;v<V;v++) if(rPos[v]==1) firstInt[rAtom[v]]=v;
    for(size_t k=0;k<atoms.size();k++){ if(atoms[k].gen<mingen) continue; ll L=atoms[k].b-atoms[k].a; for(ll i:{L/4,L/2,(3*L)/4}) if(i>=1&&i<L) centres.push_back(firstInt[k]+i-1); }
    mt19937_64 rng(12345); for(int t=0;t<nrand;t++) centres.push_back(rng()%V);
    sort(centres.begin(),centres.end()); centres.erase(unique(centres.begin(),centres.end()),centres.end());
  }
  // buckets: type(0 base,1 rung) x rb (0:r=1,1:r=2,2:r=3,3:r>=4)
  struct Best{ double ratio=0; ll v=-1,r=0,ball=0; };
  Best gb[2][4]; ll viol45=0, viol21=0, viol3=0; ll c3pairs=0;
  #pragma omp parallel
  { Best lb[2][4]; ll lv45=0,lv21=0,lv3=0,lc3=0; vector<int> dist(V,-1); vector<ll> q(V);
    #pragma omp for schedule(dynamic,32) nowait
    for(size_t ci=0;ci<centres.size();ci++){ ll c=centres[ci]; int ty=c<=S?0:1;
      ll h=0,t=0; q[t++]=c; dist[c]=0; ll cum=1; int curd=0;
      // level-order BFS
      ll levelEnd=t;
      while(h<t){ // process one level
        while(h<levelEnd){ ll u=q[h++]; for(int e=0;e<deg[u];e++){ ll w=adj[u][e]; if(dist[w]<0){dist[w]=dist[u]+1;q[t++]=w;} } }
        if(t==levelEnd) break;
        curd++; cum+=t-levelEnd; levelEnd=t;
        double ratio=(double)cum/curd; int rb=curd>=4?3:curd-1;
        if(ratio>lb[ty][rb].ratio){lb[ty][rb]={ratio,c,curd,cum};}
        if(cum>45LL*curd) lv45++; if(ty==0&&cum>21LL*curd) lv21++;
      }
      // after full BFS, ratios for r beyond eccentricity are smaller; fine.
      if(ty==0){ ll x=c; for(ll y=0;y<=S;y++){ if(dist[y]!=llabs(x-y)) lv3++; lc3++; }
        for(ll w=S+1;w<V;w++){ auto&A=atoms[rAtom[w]]; ll i=rPos[w]; ll f=min(i+llabs(A.a-x),(A.b-A.a)-i+llabs(A.b-x)); if(dist[w]!=f) lv3++; lc3++; } }
      for(ll k=0;k<t;k++) dist[q[k]]=-1;
    }
    #pragma omp critical
    { for(int a=0;a<2;a++)for(int b=0;b<4;b++) if(lb[a][b].ratio>gb[a][b].ratio) gb[a][b]=lb[a][b]; viol45+=lv45; viol21+=lv21; viol3+=lv3; c3pairs+=lc3; }
  }
  auto desc=[&](ll v){ char buf[200]; if(v<=S){ if(endOwner[v]>=0){auto&A=atoms[endOwner[v]]; snprintf(buf,200,"base %lld (%s end of gen-%d atom [%lld,%lld])",v,v==A.a?"left":"right",A.gen,A.a,A.b);} else snprintf(buf,200,"base %lld (not an atom end)",v);} else { auto&A=atoms[rAtom[v]]; snprintf(buf,200,"rung of gen-%d atom [%lld,%lld], position %lld/%lld",A.gen,A.a,A.b,rPos[v],A.b-A.a);} return string(buf); };
  printf("C2 %s mode, %zu centres (of V=%lld). violations of 45r: %lld; base-centre violations of 21r: %lld\n",mode.c_str(),centres.size(),V,viol45,viol21);
  const char* rbn[4]={"r=1","r=2","r=3","r>=4"}; const char* tyn[2]={"base","rung"};
  for(int a=0;a<2;a++)for(int b=0;b<4;b++){ auto&B=gb[a][b]; if(B.v<0) continue; printf("  C2 %s centre %s: max |B|/r = %.4f (|B|=%lld, r=%lld) at %s\n",tyn[a],rbn[b],B.ratio,B.ball,B.r,desc(B.v).c_str()); }
  printf("C3 %s: %lld (base-centre, vertex) distance pairs checked, %lld mismatches\n",viol3==0?"PASS":"FAIL",c3pairs,viol3);
  printf("C2 %s\n",viol45==0?"PASS":"FAIL");
}
