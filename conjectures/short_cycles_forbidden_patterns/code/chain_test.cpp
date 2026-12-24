// Follows random chains (PROOF.md) in random digraphs without in-pendant, quasi-k-cycles (4 <= k <= l+1) and directed cycles of
// length at most l, and counts how often step (3) ("P") and step (4) ("Q") fail. Up to 14 vertices.
//   g++ -O2 -std=c++17 chain_test.cpp -o chain_test && ./chain_test SEED L SECONDS       (for example 1 3 60)
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; mt19937 R;
int n,l; U O[16],I[16];
bool nadj(int a,int b){return a!=b && !(O[a]>>b&1) && !(O[b]>>a&1);}
int girth(){int best=99;for(int s=0;s<n;s++){U cur=1u<<s;for(int k=1;k<=l;k++){U nx=0;for(int i=0;i<n;i++)if(cur>>i&1)nx|=O[i];if(nx>>s&1){best=min(best,k);break;}cur=nx;}}return best;}
// triangle a->b->c,a->c with p
int tw; 
bool inpOrOut(bool out){for(int b=0;b<n;b++)for(int a=0;a<n;a++)if(O[a]>>b&1)for(int c=0;c<n;c++)if((O[b]>>c&1)&&(O[a]>>c&1))for(int p=0;p<n;p++){bool e=out?(O[b]>>p&1):(O[p]>>b&1);if(e&&p!=a&&p!=c&&nadj(p,a)&&nadj(p,c))return true;}return false;}
bool XY(bool y){for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(O[u]>>v&1)for(int t=0;t<n;t++)if(O[v]>>t&1)for(int s=0;s<n;s++)if((O[t]>>s&1)&&(O[v]>>s&1)){ // u->v->t->s, v->s
 if(y){if((O[u]>>t&1)&&nadj(u,s))return true;}else{if((O[u]>>s&1)&&nadj(u,t))return true;}}return false;}
bool ext(vector<int>&x,int m){ // extend induced path to T_m
 int k=x.size(); int e=x.back();
 for(int z=0;z<n;z++)if(O[e]>>z&1){bool ok=true;for(int i=1;i<k-1;i++)if(x[i]==z||!nadj(x[i],z)){ok=false;break;}if(!ok||z==x[0])continue;
  if(k+1>=4&&(O[x[0]]>>z&1))return true;
  if(k+1<m&&k>=2&&nadj(x[0],z)){x.push_back(z);if(ext(x,m))return true;x.pop_back();}
 }return false;}
bool twisted(){for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(O[a]>>b&1){vector<int>x={a,b};if(ext(x,l+1))return true;}return false;}
U reach(int s,U B){U r=1u<<s;for(;;){U q=r;for(int i=0;i<n;i++)if(r>>i&1)q|=O[i]&B;if(q==r)return r;r=q;}}
vector<U> minclosed(U B){vector<U> v;for(int i=0;i<n;i++)if(B>>i&1){U r=reach(i,B);bool mn=true;for(int j=0;j<n;j++)if((r>>j&1)&&reach(j,B)!=r)mn=false;if(mn&&find(v.begin(),v.end(),r)==v.end())v.push_back(r);}return v;}
int main(int c,char**a){R.seed(atoi(a[1]));l=atoi(a[2]);double T=atof(a[3]);auto t0=chrono::steady_clock::now();
 long g=0,big=0,qf=0,qfall=0,pf=0,cntf=0,outg=0,xg=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){
  // start: ring product
  int r=1+R()%2,s=l*r+1; int q=R()%3==0?l+1:1; n=s*q; if(n>14||n<5){r=1;s=l+1+R()%3;q=1;n=s;}
  int add=R()%5; int base=n; n=min(14,n+add);
  for(int i=0;i<16;i++)O[i]=0;
  for(int i=0;i<base;i++){int A=i/q,b=i%q;for(int j=0;j<base;j++){int C=j/q,d=j%q;if(A!=C){int k=(C-A+s)%s;if(k>=1&&k<=r)O[i]|=1u<<j;}else if(q>1&&(d-b+q)%q==1)O[i]|=1u<<j;}}
  // extra points copy of a random point
  for(int i=base;i<n;i++){int w=R()%i;O[i]=O[w];for(int j=0;j<i;j++)if(j!=w&&(O[j]>>w&1))O[j]|=1u<<i;if(R()%2)O[w]|=1u<<i;}
  if(girth()<=l||inpOrOut(false)||twisted())continue;
  for(int st=0;st<400;st++){U sv[16];memcpy(sv,O,sizeof O);int k=1+R()%4;for(int z=0;z<k;z++){int x=R()%n,y=R()%n;if(x==y)continue;if(O[x]>>y&1)O[x]&=~(1u<<y);else if(!(O[y]>>x&1))O[x]|=1u<<y;}
   bool ok=true;for(int i=0;i<n;i++)if(!O[i])ok=false;
   if(!ok||girth()<=l||inpOrOut(false)||twisted()){memcpy(O,sv,sizeof O);continue;}
   g++;bool op=inpOrOut(true),x=XY(false),y=XY(true);outg+=op;xg+=x&&y&&op;
   // random chain, length L
   int L=3*l+6;vector<int>Y;vector<U>K,B;Y.push_back(R()%n);K.push_back(1u<<Y[0]);bool stop=false,nt=false;
   for(int p=0;;p++){B.push_back(O[Y[p]]&~K[p]);if(!B[p]){stop=true;break;}if(p==L)break;auto v=minclosed(B[p]);U k2=v[R()%v.size()];K.push_back(k2);if(k2&(k2-1))nt=true;
     vector<int>cand;int best=99;for(int i=0;i<n;i++)if(k2>>i&1){int dd=__builtin_popcount(O[i]&k2);if(R()%3==0)dd=0;if(dd<best){best=dd;cand.clear();}if(dd==best)cand.push_back(i);}
     Y.push_back(cand[R()%cand.size()]);}
   big+=nt;int N=B.size();
   for(int i=0;i<N;i++)for(int j=i+1;j<N&&j<=i+l-1;j++)if(B[i]&B[j])pf++;
   for(int i=1;i<N;i++)if(i+l-1<N&&(K[i]&B[i+l-1])){qfall++;if(!(op&&x&&y))qf++;}
  }
 }
 printf("l=%d networks %ld, chain with a big set %ld, out-pendant present %ld, all three present %ld | P fails %ld, Q fails (one missing) %ld, Q fails (all three present) %ld\n",l,g,big,outg,xg,pf,qf,qfall-qf);
}
