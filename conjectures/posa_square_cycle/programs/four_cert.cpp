// CEGAR: few moves (closed under permutations of the r points) so that the mean of ones per place is <= NUM/DEN
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef vector<u> V;
int r,W;map<u,vector<int>> req;
bool adjc(int a,int b){return abs(a-b)<=2;}
void go(int w,vector<int>&p,int used,u rq,int need){
  int a=p[p.size()-2],b=p.back();int cnt=p.size()-2;
  auto add=[&](int s,int t,u&q)->bool{ if(s<16&&t<16)return adjc(s,t); if(s>=16&&t>=16)return true; if(s<16)swap(s,t); q|=1ull<<((s-16)+r*t);return true;};
  if(cnt==need){u q=rq;if(add(a,w-2,q)&&add(b,w-2,q)&&add(b,w-1,q)){if(!req.count(q)){auto pp=p;pp.push_back(w-2);pp.push_back(w-1);req[q]=pp;}}return;}
  int M=w-4;
  int firstNew=0;while(firstNew<r&&(used>>(M+firstNew)&1))firstNew++;
  for(int i=0;i<M+r;i++)if(!(used>>i&1)){if(i>=M&&i-M>firstNew)continue; // points in order of first use
    int v=i<M?i+2:16+i-M;u q=rq;if(!add(a,v,q)||!add(b,v,q))continue;p.push_back(v);go(w,p,used|1<<i,q,need);p.pop_back();}
}
int main(int ac,char**v){r=atoi(v[1]);W=atoi(v[2]);int NUM=atoi(v[3]),DEN=atoi(v[4]);size_t LIM=atoll(v[5]);
  for(int w=4;w<=W;w++)for(int nd=w-3;nd<=w-4+r;nd++){vector<int>p={0,1};go(w,p,0,0,nd);}
  // canonical under permutation? keep first-use order representatives, minimal ones
  vector<int> pm(r);vector<vector<int>> perms;iota(pm.begin(),pm.end(),0);do perms.push_back(pm);while(next_permutation(pm.begin(),pm.end()));
  auto act=[&](u x,const vector<int>&q){u z=0;for(int t=0;t<W;t++)for(int i=0;i<r;i++)if(x>>(r*t+i)&1)z|=1ull<<(r*t+q[i]);return z;};
  fprintf(stderr,"raw moves (reps) %zu\n",req.size());
  V reps;{vector<u> a;set<u> seen;for(auto&x:req){u best=~0ull;for(auto&q:perms)best=min(best,act(x.first,q));if(seen.insert(best).second)a.push_back(best);}
    sort(a.begin(),a.end(),[](u x,u y){int p=__builtin_popcountll(x),q=__builtin_popcountll(y);return p!=q?p<q:x<y;});reps=a;}
  fprintf(stderr,"orbits %zu\n",reps.size());

  int R=1<<r;u col0=0;for(int t=0;t<W;t++)col0|=1ull<<(r*t);
  auto canon=[&](u x,int&pk){u b=~0ull;for(size_t k=0;k<perms.size();k++){u z=0;for(int i=0;i<r;i++)z|=((x>>i)&col0)<<perms[k][i];if(z<b)b=z,pk=k;}return b;};
  vector<u> cand;{ifstream in(v[6]);u x;while(in>>x)cand.push_back(x);}
  struct Aut{V st;vector<array<int,16>> nx;vector<array<int,16>> pk;vector<int> f;bool ok;V m;};
  auto build=[&](const vector<u>&ch,size_t lim)->Aut{Aut A;A.ok=false;set<u> as;for(u x:ch)for(auto&q:perms)as.insert(act(x,q));V m(as.begin(),as.end());A.m=m;
    V en;for(u x:m){int hi=(63-__builtin_clzll(x))/r;en.push_back(x<<(r*(W-1-hi)));}
    set<u> pre;for(u x:m){int hi=(63-__builtin_clzll(x))/r;for(int j=0;j<hi;j++){u q=x&((1ull<<(r*(j+1)))-1);if(q)pre.insert(q<<(r*(W-2-j)));}}
    V pr(pre.begin(),pre.end());vector<V> prc(R),enc(R);for(int a=0;a<R;a++){for(u q:pr)if(((q>>(r*(W-2)))&~(u)a)==0)prc[a].push_back(q);for(u q:en)if(((q>>(r*(W-1)))&~(u)a)==0)enc[a].push_back(q);}
    unordered_map<u,int> id;auto get=[&](u s){auto it=id.find(s);if(it!=id.end())return it->second;int i=A.st.size();id[s]=i;A.st.push_back(s);return i;};get(0);
    for(size_t i=0;i<A.st.size();i++){array<int,16> z,pz;z.fill(-1);pz.fill(0);for(int a=0;a<R;a++){u M=A.st[i]|((u)a<<(r*(W-1)));bool ok=true;for(u x:enc[a])if((M&x)==x){ok=false;break;}if(!ok)continue;u s=M>>r,c=0;for(u q:prc[a])if((s&q)==q)c|=q;int k=0;u cc=canon(c,k);z[a]=get(cc);pz[a]=k;}A.nx.push_back(z);A.pk.push_back(pz);if(A.st.size()>lim)return A;}
    int S=A.st.size();A.f.assign(S,0);for(int it=0;it<400;it++){bool chg=false;for(int i=0;i<S;i++)for(int a=0;a<R;a++)if(A.nx[i][a]>=0){int w=A.f[A.nx[i][a]]+DEN*__builtin_popcount(a)-NUM;if(w>A.f[i])A.f[i]=w,chg=true;}if(!chg){A.ok=true;return A;}if(A.f[0]>500)return A;}return A;};
  Aut A=build(cand,LIM);fprintf(stderr,"start %zu orbits states %zu ok %d\n",cand.size(),A.st.size(),A.ok);if(!A.ok)return 1;
  auto t0=time(0);
  for(size_t i=cand.size();i-->0;){if(ac>8)break;auto c2=cand;c2.erase(c2.begin()+i);Aut B=build(c2,A.st.size()+50);if(B.ok&&B.st.size()<=A.st.size()){A=B;cand=c2;}}
  fprintf(stderr,"pruned %zu orbits states %zu f0 %d max %d\n",cand.size(),A.st.size(),A.f[0],*max_element(A.f.begin(),A.f.end()));
  ofstream o(v[7]);int S=A.st.size();o<<S<<" "<<cand.size()<<"\n";
  // representative -> witness
  for(u x:cand){vector<int> wit;for(auto&kv:req){for(auto&q:perms)if(act(kv.first,q)==x){wit=kv.second;for(int&z:wit)if(z>=16)z=16+q[z-16];break;}if(!wit.empty())break;}int hi=(63-__builtin_clzll(x))/r;o<<x<<" "<<W-1-hi;for(int z:wit)o<<" "<<z;o<<"\n";}
  auto inv=[&](const vector<int>&q){vector<int> z(r);for(int i=0;i<r;i++)z[q[i]]=i;return z;};
  auto enc4=[&](const vector<int>&q){int z=0;for(int i=0;i<r;i++)z|=q[i]<<(2*i);return z;};
  for(int i=0;i<S;i++){o<<A.st[i]<<" "<<A.f[i];for(int a=0;a<R;a++){if(A.nx[i][a]>=0)o<<" "<<A.nx[i][a]<<" "<<enc4(inv(perms[A.pk[i][a]]));else{u M=A.st[i]|((u)a<<(r*(W-1)));bool fd=false;for(size_t k=0;k<cand.size()&&!fd;k++){int hi=(63-__builtin_clzll(cand[k]))/r;for(auto&q:perms){u x=act(cand[k],q)<<(r*(W-1-hi));if((M&x)==x){o<<" "<<-1-(int)k<<" "<<enc4(q);fd=true;break;}}}if(!fd){fprintf(stderr,"??\n");return 1;}}}o<<"\n";}
}
