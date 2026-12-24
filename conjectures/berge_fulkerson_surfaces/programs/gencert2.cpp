#include <omp.h>

#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef array<int,6> T;
static u64 key(T t){ sort(t.begin(),t.end()); u64 r=0; for(int i=0;i<6;i++) r=r<<10|(u64)t[i]; return r;}
static T unkey(u64 r){T t; for(int i=5;i>=0;i--){t[i]=r&1023; r>>=10;} return t;}
int n,k,ne; vector<array<int,2>> E; vector<int> endv; vector<u64> K; vector<int> rd; unordered_map<u64,int> ix; vector<char> need; double Wn=6,Wz=4; vector<int> cl; vector<float> price; vector<vector<int>> AU;
struct Tr{ int z,e; int S[3]; int tgt; vector<pair<int,Tr*>> ch; double c; int leaves;};
int cur_r; T ct; int C[6];
#pragma omp threadprivate(cur_r,ct,C)

int target(int*S){ T s=ct; for(int z=0;z<3;z++){s[C[2*z]]^=S[z]; s[C[2*z+1]]^=S[z];} auto it=ix.find(key(s)); return cl[it->second];}
double tcost(int g){ return 1+(need[g]?0:price[g]); }
// best leaf from known pairs
bool leaf(vector<int>*kn,int zmax,Tr&t){ double best=1e18; int B[3]={0,0,0},bt=-1; int c0=1<<kn[0].size(), c1=zmax>1?1<<kn[1].size():1, c2=zmax>2?1<<kn[2].size():1; for(int a=0;a<c0;a++)for(int b=0;b<c1;b++)for(int d=0;d<c2;d++){int S[3]={0,0,0}; for(size_t i=0;i<kn[0].size();i++) if(a>>i&1) S[0]|=kn[0][i]; if(zmax>1) for(size_t i=0;i<kn[1].size();i++) if(b>>i&1) S[1]|=kn[1][i]; if(zmax>2) for(size_t i=0;i<kn[2].size();i++) if(d>>i&1) S[2]|=kn[2][i]; if(!S[0]&&!S[1]&&!S[2]) continue; int g=target(S); if(rd[g]>=0&&rd[g]<cur_r){double c=tcost(g); if(c<best){best=c;bt=g;memcpy(B,S,sizeof S);}}} if(bt<0) return false; t.z=-1; memcpy(t.S,B,sizeof B); t.tgt=bt; t.c=best; t.leaves=1; t.ch.clear(); return true;}
Tr* solve(vector<int>*kn,int*D,int zmax,const int*ord,double bound,bool root){ Tr t; if(leaf(kn,zmax,t)) return new Tr(t); int z=-1; for(int q=0;q<zmax;q++) if(D[ord[q]]){z=ord[q];break;} if(z<0) return nullptr; Tr* best=nullptr; int D0=D[z];
  for(int e=0;e<k;e++) if(D0>>e&1){ Tr*r=new Tr; r->z=z;r->e=e;r->c=0;r->leaves=0; bool ok=true; for(int f=0;f<k&&ok;f++) if(f!=e&&(D0>>f&1)){ kn[z].push_back(1<<e|1<<f); D[z]=D0&~(1<<e|1<<f); Tr*s=solve(kn,D,zmax,ord,bound-r->c,false); kn[z].pop_back(); D[z]=D0; if(!s){ok=false;break;} r->ch.push_back({f,s}); r->c+=s->c; r->leaves+=s->leaves; if(r->c>=bound){ok=false;} } if(ok&&(!best||r->c<best->c)){best=r;bound=min(bound,r->c);} if(!root||zmax>1) if(e>=0) break; }
  return best; }
void mark(Tr*t){ if(t->z<0){need[t->tgt]=1;return;} for(auto&c:t->ch) mark(c.second);}
long nl=0,nq=0; void pr(Tr*t,vector<int>&num,FILE*f){ if(t->z<0){fprintf(f," L %d %d %d %d",t->S[0],t->S[1],t->S[2],num[t->tgt]);nl++;return;} nq++; fprintf(f," Q %d %d %zu",t->z,t->e,t->ch.size()); for(auto&c:t->ch){fprintf(f," %d",c.first); pr(c.second,num,f);} }
bool wit(T t,vector<int>&L){ // labelling of the patch with ends given
  int m=ne+k; vector<vector<int>> inc(n); for(int e=0;e<ne;e++){inc[E[e][0]].push_back(e);inc[E[e][1]].push_back(e);} for(int e=0;e<k;e++)inc[endv[e]].push_back(ne+e); L.assign(m,0); for(int e=0;e<k;e++) for(int i=0;i<6;i++) if(t[i]>>e&1) L[ne+e]|=1<<i;
  function<bool()> go=[&]()->bool{ int bv=-1,bf=9; for(int v=0;v<n;v++){int fr=0,u=0; for(int e:inc[v]){ if(!L[e]) fr++; else {if(u&L[e])return false; u|=L[e];}} if(fr==0){ if(u!=63) return false; continue;} if(fr<bf){bf=fr;bv=v;}} if(bv<0) return true; int u=0; vector<int> fr; for(int e:inc[bv]) if(!L[e]) fr.push_back(e); else u|=L[e]; int rem=63^u; if(bf==1){ if(__builtin_popcount(rem)!=2)return false; L[fr[0]]=rem; if(go())return true; L[fr[0]]=0; return false;} for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){int a=1<<i|1<<j; if((a&rem)!=a)continue; L[fr[0]]=a; if(go())return true; L[fr[0]]=0;} return false;};
  return go(); }

int main(int argc,char**argv){ // patch rd start out Wn Wz passes autfile
  ifstream pf(argv[1]); pf>>n>>k>>ne; E.resize(ne); for(auto&e:E)pf>>e[0]>>e[1]; endv.resize(k); for(auto&v:endv)pf>>v; ifstream rf(argv[2],ios::binary|ios::ate); size_t N=rf.tellg()/12; rf.seekg(0); K.resize(N); rd.resize(N); rf.read((char*)K.data(),8*N); rf.read((char*)rd.data(),4*N); ix.reserve(2*N); for(size_t i=0;i<N;i++) ix[K[i]]=i; Wn=atof(argv[5]); Wz=atof(argv[6]); int passes=atoi(argv[7]); { ifstream af(argv[8]); int na; af>>na; AU.assign(na,vector<int>(k)); for(auto&a:AU)for(auto&x:a)af>>x; }
  cl.assign(N,0);
  #pragma omp parallel for schedule(static)
  for(size_t i=0;i<N;i++){ T t=unkey(K[i]); u64 b=~0ull; for(auto&a:AU){T s; s.fill(0); for(int c=0;c<6;c++) for(int e=0;e<k;e++) if(t[c]>>e&1) s[c]|=1<<a[e]; b=min(b,key(s));} cl[i]=ix.find(b)->second; }
  vector<int> st; { ifstream sf(argv[3]); u64 x; while(sf>>x) st.push_back(cl[ix.at(x)]); sort(st.begin(),st.end()); st.erase(unique(st.begin(),st.end()),st.end()); }
  int mr=0; for(int r:rd) mr=max(mr,r); vector<vector<int>> by(mr+1); for(size_t i=0;i<N;i++) if(rd[i]>=0&&cl[i]==(int)i) by[rd[i]].push_back(i); price.assign(N,Wn); for(size_t i=0;i<N;i++) if(rd[i]==0) price[i]=Wz; vector<int> use(N,0); long bestc=1e18;
  for(int ps=0;ps<passes;ps++){ need.assign(N,0); for(int i:st) need[i]=1; vector<Tr*> sol(N,nullptr); vector<array<int,6>> spl(N); long strong=0; bool fail=false; fill(use.begin(),use.end(),0);
  for(int r=mr;r>0;r--){ vector<int> todo; for(int i:by[r]) if(need[i]) todo.push_back(i);
    #pragma omp parallel for schedule(dynamic,8) reduction(+:strong)
    for(size_t q0=0;q0<todo.size();q0++){ int i=todo[q0]; cur_r=r; ct=unkey(K[i]); Tr*best=nullptr; int BC[6]; vector<array<int,3>> pr; for(int a=0;a<6;a++)for(int b=a+1;b<6;b++) if(ct[a]!=ct[b]) pr.push_back({__builtin_popcount(ct[a]^ct[b]),a,b}); sort(pr.begin(),pr.end()); int ord0[3]={0,1,2}; for(auto&p:pr){ if(best&&p[0]-1>=best->c) break; int q=2; C[0]=p[1];C[1]=p[2]; for(int c=0;c<6;c++) if(c!=p[1]&&c!=p[2]) C[q++]=c; int D[3]={ct[C[0]]^ct[C[1]],0,0}; vector<int> kn[3]; Tr*t=solve(kn,D,1,ord0,best?best->c:1e18,true); if(t&&(!best||t->c<best->c)){best=t;memcpy(BC,C,sizeof C);} }
     if(!best){ strong++; int perm[6]={0,1,2,3,4,5}; do{ if(perm[0]>perm[1]||perm[2]>perm[3]||perm[4]>perm[5]) continue; memcpy(C,perm,sizeof C); int D[3]; for(int z=0;z<3;z++)D[z]=ct[C[2*z]]^ct[C[2*z+1]]; vector<int> kn[3]; Tr*t=solve(kn,D,3,ord0,best?best->c:1e18,false); if(t&&(!best||t->c<best->c)){best=t;memcpy(BC,C,sizeof C);} }while(next_permutation(perm,perm+6)); }
     if(!best){fprintf(stderr,"no tree for type %llu rank %d\n",K[i],r);exit(1);} sol[i]=best; for(int q=0;q<6;q++) spl[i][q]=BC[q]; mark(best);} }
  vector<int> num(N,-1); int c=0; size_t n0=0; map<int,int> h; for(int r=0;r<=mr;r++) for(int i:by[r]) if(need[i]){num[i]=c++; h[r]++; if(!r)n0++;} long lv=0; function<void(Tr*)> cnt=[&](Tr*t){ if(t->z<0){lv++;use[t->tgt]++;return;} for(auto&x:t->ch)cnt(x.second);}; for(size_t i=0;i<N;i++) if(sol[i]) cnt(sol[i]);
  printf("pass %d start %zu needed %d (extend %zu) leaves %ld strong %ld\n",ps,st.size(),c,n0,lv,strong); fflush(stdout); long score=lv+4*n0+4*c;
  if(score<bestc){ bestc=score; nl=nq=0; FILE*f=fopen(argv[4],"w"); fprintf(f,"%d %d %d %d\n",n,k,ne,c); for(int r=0;r<=mr;r++) for(int i:by[r]) if(need[i]){ T t=unkey(K[i]); fprintf(f,"%d",num[i]); for(int q=0;q<6;q++)fprintf(f," %d",t[q]); if(!r){vector<int>L; if(!wit(t,L)){fprintf(stderr,"no witness\n");return 1;} fprintf(f," W"); for(int e=0;e<ne;e++)fprintf(f," %d",L[e]); } else {fprintf(f," T"); for(int q=0;q<6;q++)fprintf(f," %d",spl[i][q]); pr(sol[i],num,f);} fprintf(f,"\n"); } fclose(f);}
  for(size_t i=0;i<N;i++) if(cl[i]==(int)i&&rd[i]>=0){ float b=rd[i]==0?Wz:Wn; if(use[i]) price[i]=b*(0.15f+2.0f/(1+use[i])); else price[i]=min(price[i]*1.5f,b*6); }
  }
  printf("score %ld\n",bestc); }
