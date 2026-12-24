// random test of the main lemma: G no cycle <=2j, H = greedy saturated extension; check sum Phi(R^t) <= j Phi(H); also closure and (3) for random tournament extensions
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef mt19937_64 Rn; int n,j;
typedef vector<u32> Rel;
u32 im(const Rel&G,u32 X){u32 r=0;for(u32 m=X;m;m&=m-1)r|=G[__builtin_ctz(m)];return r;}
Rel mul(const Rel&A,const Rel&B){Rel C(n);for(int i=0;i<n;i++)C[i]=im(B,A[i]);return C;}
bool ori(const Rel&H){for(int i=0;i<n;i++){if(!(H[i]>>i&1))return false;for(int k=0;k<i;k++)if((H[i]>>k&1)&&(H[k]>>i&1))return false;}return true;}
int f(const vector<Rel>&P,u32 X){int r=-j*__builtin_popcount(X);for(int s=1;s<=j;s++)r+=__builtin_popcount(im(P[s],X));return r;}
int Phi(const vector<Rel>&P,const Rel&H){int r=0;for(int i=0;i<n;i++)r+=f(P,H[i]);return r;}
Rel res(const Rel&Gt,const Rel&H){Rel R(n);for(int x=0;x<n;x++){u32 a=(1u<<n)-1;for(int y=0;y<n;y++)if(Gt[y]>>x&1)a&=H[y];R[x]=a;}return R;}
int main(int ac,char**av){j=atoi(av[1]);double T=atof(av[2]);Rn g(atoi(av[3]));auto t0=chrono::steady_clock::now();long c1=0,c2=0,tight=0,b1=0,b2=0,thm=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){n=2*j+1+g()%(14-2*j);Rel G(n);for(int i=0;i<n;i++)G[i]=1u<<i;int tr=g()%(n*n);auto pw=[&]{vector<Rel>P(j+1);P[1]=G;P[0]=Rel(n);for(int s=2;s<=j;s++)P[s]=mul(P[s-1],G);return P;};
  while(tr--){int a=g()%n,b=g()%n;if(a==b||(G[a]>>b&1))continue;G[a]|=1u<<b;if(!ori(pw()[j]))G[a]^=1u<<b;}auto P=pw();
  // theorem itself
  {bool ok=false;Rel K=mul(P[j],G);for(int v=0;v<n;v++)if(__builtin_popcount(K[v])-1>=(j+1)*(__builtin_popcount(G[v])-1))ok=true;thm++;if(!ok){puts("THEOREM FAILS");return 1;}}
  Rel H=P[j];
  // random tournament extension
  {Rel K=H;for(int a=0;a<n;a++)for(int b=0;b<a;b++)if(!(K[a]>>b&1)&&!(K[b]>>a&1)){if(g()&1)K[a]|=1u<<b;else K[b]|=1u<<a;}int s=0;for(int t=1;t<=j;t++){Rel R=res(P[t],K);s+=Phi(P,R);if(!ori(mul(R,P[t])))b1++;}c1++;if(s>j*Phi(P,K)){puts("TOURN FAIL");return 1;}}
  // random partial extension then saturate
  {for(int a=0;a<n;a++)for(int b=0;b<a;b++)if(!(H[a]>>b&1)&&!(H[b]>>a&1)&&g()%4==0){if(g()&1)H[a]|=1u<<b;else H[b]|=1u<<a;}
   bool ch=true;while(ch){ch=false;for(int u=0;u<n&&!ch;u++){u32 fr=0;for(int y=0;y<n;y++)if(!(H[u]>>y&1)&&!(H[y]>>u&1))fr|=1u<<y;int f0=f(P,H[u]);for(u32 S=fr;S;S=(S-1)&fr)if(f(P,H[u]|S)<f0){H[u]|=S;ch=true;break;}}}
   int s=0;for(int t=1;t<=j;t++){Rel R=res(P[t],H);s+=Phi(P,R);if(!ori(mul(R,P[t])))b1++;}c2++;int d=j*Phi(P,H)-s;if(d==0)tight++;if(d<0){puts("SAT FAIL");return 1;}}
 }
 printf("j=%d graphs=%ld tournaments ok=%ld saturated ok=%ld tight=%ld closure bad=%ld\n",j,thm,c1,c2,tight,b1);}
