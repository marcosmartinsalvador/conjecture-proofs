// certificate: classes with known ones P, potential f (max future of 8|a|-15), targets / forbidden pattern
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef vector<u> V;
int r,W;map<u,vector<int>> req;
bool adjc(int a,int b){return abs(a-b)<=2;}
void go(int w,vector<int>&p,int used,u rq,int need){
  int a=p[p.size()-2],b=p.back();int cnt=p.size()-2;
  auto add=[&](int s,int t,u&q)->bool{ if(s<16&&t<16)return adjc(s,t); if(s>=16&&t>=16)return true; if(s<16)swap(s,t); q|=1ull<<((s-16)+r*t);return true;};
  if(cnt==need){u q=rq;if(add(a,w-2,q)&&add(b,w-2,q)&&add(b,w-1,q)){auto pp=p;pp.push_back(w-2);pp.push_back(w-1);if(!req.count(q)||req[q].size()>pp.size())req[q]=pp;}return;}
  int M=w-4;
  for(int i=0;i<M+r;i++)if(!(used>>i&1)){int v=i<M?i+2:16+i-M;u q=rq;if(!add(a,v,q)||!add(b,v,q))continue;p.push_back(v);go(w,p,used|1<<i,q,need);p.pop_back();}
}
int main(int c,char**v){r=3;W=7;
  for(int w=4;w<=W;w++)for(int nd=w-3;nd<=w-4+r;nd++){vector<int>p={0,1};go(w,p,0,0,nd);}
  vector<u> a0;for(auto&x:req)a0.push_back(x.first);sort(a0.begin(),a0.end(),[](u x,u y){int a=__builtin_popcountll(x),b=__builtin_popcountll(y);return a!=b?a<b:x<y;});
  V m;for(u x:a0){bool ok=true;for(u y:m)if((x&y)==y){ok=false;break;}if(ok)m.push_back(x);}
  V en;vector<int> sh;for(u x:m){int hi=(63-__builtin_clzll(x))/r;en.push_back(x<<(r*(W-1-hi)));sh.push_back(W-1-hi);}
  int R=1<<r;u SM=(1ull<<(r*(W-1)))-1;
  unordered_map<u,int> id;V st;vector<vector<int>> nx;auto get=[&](u s){auto it=id.find(s);if(it!=id.end())return it->second;int i=st.size();id[s]=i;st.push_back(s);return i;};
  
  // prefixes: for pattern x with top column hi, prefix with columns <=j placed so that column j is the last known (W-2)
  set<u> pre;for(u x:m){int hi=(63-__builtin_clzll(x))/r;for(int j=0;j<hi;j++){u q=x&((1ull<<(r*(j+1)))-1);if(q)pre.insert(q<<(r*(W-2-j)));}}
  V pr(pre.begin(),pre.end());fprintf(stderr,"prefixes %zu\n",pr.size());
  auto can=[&](u s){u z=0;for(u q:pr)if((s&q)==q)z|=q;return z;};
  get(0);for(size_t i=0;i<st.size();i++){vector<int> z(R,-1);for(int a=0;a<R;a++){u M=st[i]|((u)a<<(r*(W-1)));bool ok=true;for(u x:en)if((M&x)==x){ok=false;break;}if(ok)z[a]=get(can(M>>r));}nx.push_back(z);}
int S=st.size(),n=S;vector<int> cl(S);for(int i=0;i<S;i++)cl[i]=i;
  V P(n,SM);vector<vector<int>> t(n);for(int i=0;i<S;i++){P[cl[i]]&=st[i];if(t[cl[i]].empty()){t[cl[i]].resize(R);for(int a=0;a<R;a++)t[cl[i]][a]=nx[i][a]<0?-1:cl[nx[i][a]];}}
  vector<int> f(n,0);while(1){bool ch=false;for(int i=0;i<n;i++)for(int a=0;a<R;a++)if(t[i][a]>=0){int w=f[t[i][a]]+8*__builtin_popcount(a)-15;if(w>f[i])f[i]=w,ch=true;}if(!ch)break;}
  int bad=0;set<int> usedp;vector<vector<int>> pt(n,vector<int>(R,-1));
  for(int i=0;i<n;i++)for(int a=0;a<R;a++){u M=P[i]|((u)a<<(r*(W-1)));if(t[i][a]>=0){if((P[t[i][a]]&~(M>>r)))bad++;}else{int q=-1;for(size_t j=0;j<en.size();j++)if((M&en[j])==en[j]&&(q<0||usedp.count(j)))q=j;if(q<0)bad+=1000;else usedp.insert(q),pt[i][a]=q;}}
  fprintf(stderr,"classes %d bad %d patterns %zu start class %d f0 %d max f %d\n",n,bad,usedp.size(),cl[0],f[cl[0]],*max_element(f.begin(),f.end()));
  printf("%d %zu %d\n",n,m.size(),cl[0]);
  for(size_t j=0;j<m.size();j++){printf("%llu %d",m[j],sh[j]);for(int x:req[m[j]])printf(" %d",x);puts("");}
  for(int i=0;i<n;i++){printf("%llu %d",P[i],f[i]);for(int a=0;a<R;a++)printf(" %d",t[i][a]>=0?t[i][a]:-1-pt[i][a]);puts("");}
}
