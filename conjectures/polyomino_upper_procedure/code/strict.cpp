// counts twigs of C_i by (dead, open): Klarner-Rivest procedure Q
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <cmath>
using namespace std; typedef long long ll;
const int M=64; int N; // grid
int st[M*M]; // 0 unknown, 1 forbidden count.. use value: 0 free, >0 occupied/forbidden
int dxy[4]={1,M,-1,-M}; // 0 right,1 up,2 left,3 down
struct Q{int p; int f; int s;}; Q q[200];
ll fin[64], opn[64]; // closed by dead; open(i dead) by number open
void rec(int h,int t){ // head, tail; h = dead count
  if(h==t){fin[h]++;return;}
  if(h==N){opn[t-h]++;return;}
  Q c=q[h]; int f=c.f, s=c.s, o=(s+2)&3; int b=(f+2)&3;
  int y=c.p+dxy[f], w=c.p+dxy[o], x=y+dxy[o];
  bool fy=!st[y], fw=!st[w], fx=!st[x];
  // L1: w,y not in
  int sy=st[y],sw=st[w],sx=st[x];
  bool cy=sy==2,cw=sw==2,cx=sx==2; if(!cy)st[y]=1; if(!cw)st[w]=1; if(!cy&&!cw) rec(h+1,t); // L1
  if(fy){ st[y]=2; if(!cx){st[x]=1; q[t]={y,f,o}; if(!cw) rec(h+1,t+1);} // L2
    st[x]=sx;
    if(fx){ st[x]=2; q[t]={y,f,o}; q[t+1]={x,o,b}; if(!cw) rec(h+1,t+2); st[x]=0;} st[y]=1; // L3
  }
  if(fw){ st[w]=2; q[t]={w,o,b}; if(!cy) rec(h+1,t+1);         // L4
    if(fy){ st[y]=2; q[t]={w,o,b}; q[t+1]={y,f,o}; rec(h+1,t+2);} // L5
  }
  st[y]=sy;st[w]=sw;st[x]=sx;
}
int main(int c,char**v){ int mx=atoi(v[1]);
 for(N=1;N<=mx;N++){ memset(st,0,sizeof st); memset(fin,0,sizeof fin); memset(opn,0,sizeof opn);
  int o=(M/2)*M+M/2; st[o]=2; st[o-1]=st[o-1-M]=st[o-M]=st[o+1-M]=1; q[0]={o,1,2}; rec(0,1);
  ll tot=0; for(int i=1;i<=N;i++) tot+=fin[i]; for(int b=1;b<64;b++) tot+=opn[b];
  // bound: largest y with T=sum fin y^n + y^N sum opn T^b solvable
  auto ok=[&](double y){ double T=0; for(int k=0;k<200000;k++){ double s=0; for(int n=1;n<=N;n++) s+=fin[n]*pow(y,n); double e=0; for(int b=63;b>=1;b--) e=(e+opn[b])*T; s+=e*pow(y,N); if(s>1e6) return false; if(fabs(s-T)<1e-13) return true; T=s;} return true;};
  double lo=0.1,hi=0.3; for(int k=0;k<40;k++){double m=(lo+hi)/2; if(ok(m)) lo=m; else hi=m;}
  printf("i=%d |C|=%lld bound=%.6f closed:",N,tot,1/lo); for(int n=1;n<=N;n++) printf(" %lld",fin[n]); printf(" | open:"); for(int b=1;b<64;b++) if(opn[b]) printf(" %lld",opn[b]); puts(""); fflush(stdout);}
}
