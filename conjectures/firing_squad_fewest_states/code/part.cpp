// Third program: one part of the search in the order described in PROOF.md section 3 (lines one after the other), with exact bookkeeping of
// every table: weight 4^(free entries) of each branch that dies or survives. In one part: dead + good at the last line = 4^(43-split) * (cases of the part at the split).
// a 6th argument (any word) asks for firing at time 2n-2 exactly, to compare with the published count for the shortest time
// usage: part part parts split order(0 leftmost,1 rightmost) G ;  part=-1: only the tree above the split, checks that it covers all 4^43 tables
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <unordered_set>
typedef uint64_t u64; typedef unsigned __int128 u128;
static signed char D[4][4][4]; static int fr=43,G,ord; static long part,parts,split; static u64 blk=0,mine=0,nod[64],good[64][44],nodabove=0,goodabove=0; static u128 dead=0,ok=0,above=0; static long maxt=0; static bool shortest=false;
static u128 w(int f){ return (u128)1<<(2*f); }
static void lineof(int n,bool in);
struct Hist{ unsigned char c[64]; };
// history as a list of base-3 numbers, searched linearly for short runs, by set for long ones
struct Seen{ u64 a[70000]; long n; };
static Seen*H[64];
static u64 code(const unsigned char*c,int n){ u64 z=0; for(int i=1;i<=n;i++) z=z*3+c[i]; return z; }
static void go(int n,const unsigned char*c0,long t,bool in){ unsigned char c[64],y[64]; memcpy(c,c0,n+2); Seen&h=*H[n];
  int miss,fire,stay,hp; for(;;){ miss=fire=stay=0; hp=0; for(int i=1;i<=n;i++){ int v=D[c[i-1]][c[i]][c[i+1]]; if(v<0){ miss++; if(!hp||ord) hp=i; } else { if(v==3) fire=1; else stay=1; y[i]=v; } }
    if(fire&&stay) goto die; if(fire&&t+1<2*n-2) goto die; if(shortest&&!fire&&!miss&&t+1>=2*n-2) goto die; if(miss||fire) break;
    y[0]=y[n+1]=3; memcpy(c,y,n+2); t++; if(t>maxt) maxt=t; { u64 z=code(c,n); for(long j=t-1;j>=0;j--) if(h.a[j]==z) goto die; if(t>=70000) abort(); h.a[t]=z; } }
  if(!miss){ good[n][fr]++; if(!in) goodabove++; if(n==G){ if(in) ok+=w(fr); else above+=w(fr); } else lineof(n+1,in); return; }
  { if(43-fr==split){ if(in) abort(); u64 b=blk++; if(part<0){ above+=w(fr); return; } if((long)(b%parts)!=part) return; in=true; mine++; }
    signed char&e=D[c[hp-1]][c[hp]][c[hp+1]]; nod[n]++; if(!in) nodabove++; fr--; for(int v=0;v<4;v++){ e=v; go(n,c,t,in); } e=-1; fr++; return; }
  die: if(in) dead+=w(fr); else above+=w(fr); }
static void lineof(int n,bool in){ unsigned char c[64]; memset(c,0,64); c[0]=c[n+1]=3; c[1]=1; H[n]->a[0]=code(c,n); go(n,c,0,in); }
static void pr(u128 v){ char b[50]; int i=49; b[i]=0; do{ b[--i]='0'+(int)(v%10); v/=10; }while(v); printf("%s",b+i); }
int main(int c,char**a){ part=atol(a[1]); parts=atol(a[2]); split=atol(a[3]); ord=atoi(a[4]); G=atoi(a[5]); shortest=c>6; for(int i=0;i<64;i++) H[i]=new Seen; memset(D,-1,64); D[0][0][0]=0; D[0][0][3]=0; lineof(2,false);
  u64 s=0; for(int g=0;g<64;g++) s+=nod[g]; printf("part %ld order %d blk %llu mine %llu nodes %llu |",part,ord,(unsigned long long)blk,(unsigned long long)mine,(unsigned long long)s); for(int g=2;g<64;g++) if(nod[g]) printf(" %d:%llu",g,(unsigned long long)nod[g]); printf(" | good"); for(int g=2;g<64;g++) for(int h=0;h<44;h++) if(good[g][h]) printf(" %d,%d:%llu",g,h,(unsigned long long)good[g][h]);
  printf(" | above: nodes %llu good %llu | maxt %ld | ",(unsigned long long)nodabove,(unsigned long long)goodabove,maxt); if(part<0){ pr(above); printf(" all 4^43: %s\n",above==w(43)?"YES":"NO"); } else { pr(dead+ok); printf(" part covered: %s survivors ",dead+ok==w(43-split)*mine?"YES":"NO"); pr(ok); printf("\n"); } }
