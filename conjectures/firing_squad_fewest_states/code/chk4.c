// Complete search for four-state firing squad rules without a time limit.
// States 0 quiet, 1 general, 2 working, 3 = fire as a result and = border as a neighbour. No jumping back, no learning: plain case distinction.
// A rule is a table l,c,r -> 0..3. Lines 2, 3, 4, ... are run one after the other from "1 0 0 ... 0"; at the first triple without an entry every
// possible entry is tried. A branch dies when a line comes back to an earlier situation, fires in part, or fires before time 2g-2.
// Every table that is good for the lines 2..g is counted once, through the number of its free entries: cnt[g][free].
// args: maxline part parts splitdepth order(0 leftmost hole first, 1 rightmost)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8; typedef unsigned __int128 u128;
enum{ H=16, F=32, K=64 };                        // no entry yet, fire, keeps working
static u8 T[68], W[256]; static int nfree=45-2, G, part, parts, SD, ORD; static u64 cnt[64][48], nodes[64], blk; static int fired[64];
static u32 pos[6][1024], path[8][4096]; static u128 lpath[64][1<<16]; static u32 lpos[64][1<<16];
static inline u8 enc(int v){ return v<0?H:v==3?3|F:v|K; }
static inline void set(int k,u8 e){ T[k]=e; u32 q; memcpy(&q,T+((k<<2)&63),4); u32 a=((e&3)<<2|(e&0x70))*0x01010101u; q=(q&0x73737373u)|a; memcpy(W+(k<<2),&q,4);
  for(int a4=0;a4<4;a4++){ u8 z=T[a4<<4|k>>2]; W[a4<<6|k]=(z&3)<<2|((z|e)&0x70)|(e&3); } }
static void line(int g,int dep);
static void show(int g){ printf("GOOD2..%d ",g); for(int l=0;l<4;l++){ for(int c=0;c<3;c++) for(int r=0;r<4;r++) if(l<3||r<3){ u8 v=T[l<<4|c<<2|r]; putchar(v&H?'x':'0'+(v&3)); } } for(int i=2;i<=g;i++) printf(" %d",fired[i]); printf("\n"); }
static void done(int g,int t,int dep){ fired[g]=t; cnt[g][nfree]++; if(g>=9) show(g); if(g<G) line(g+1,dep); }
#define TRY(CALL) { nodes[g]++; nfree--; if(f&F){ set(k,3|F); CALL; } else { set(k,0|K); CALL; set(k,1|K); CALL; set(k,2|K); CALL; if(!(f&K)&&!early){ set(k,3|F); CALL; } } set(k,H); nfree++; }
#define SPLIT if(dep==SD&&(blk++)%parts!=part) return;
// p = border, cells, border (two bits each); STEP gives y (new cells) and f (flags)
#define DEF(NAME,LINE,STEP) static void NAME(u32 x,u32 t,int dep){ enum{ g=LINE }; u32 *pa=path[g], *pos1=pos[g]; u32 p,y,f; \
  for(;;){ pa[t]=x; pos1[x]=t; p=3u<<(2*g+2)|x<<2|3; STEP; if(__builtin_expect(f&(H|F),0)) break; t++; x=y; u32 q=pos1[x]; if(q<t&&pa[q]==x) return; } \
  int early=t+1<2*g-2; if((f&F)&&((f&K)||early)) return; if(!(f&H)){ done(g,t+1,dep); return; } \
  SPLIT int k=0; if(ORD){ for(int i=0;i<g;i++){ k=p>>(2*i)&63; if(T[k]&H) break; } } else for(int i=g-1;i>=0;i--){ k=p>>(2*i)&63; if(T[k]&H) break; } \
  TRY(NAME(x,t,dep+1)) }
DEF(s2,2, u8 a=W[p&255]; y=a&15; f=a;)
DEF(s3,3, u8 a=W[p>>2&255]; u8 b=T[p&63]; y=(a&15)<<2|(b&3); f=a|b;)
DEF(s4,4, u8 a=W[p>>4&255]; u8 b=W[p&255]; y=(a&15)<<4|(b&15); f=a|b;)
DEF(s5,5, u8 a=W[p>>6&255]; u8 b=W[p>>2&255]; u8 c=T[p&63]; y=(a&15)<<6|(b&15)<<2|(c&3); f=a|b|c;)
static void sg(int g,u128 x,u32 t,int dep){ u128 *pa=lpath[g]; u32 *lp=lpos[g]; u128 p,y; u32 f;
  for(;;){ if(t>=(1<<16)-2){ printf("LONG line %d\n",g); fflush(stdout); exit(3); } u32 h=(u32)(((u64)x*0x9E3779B97F4A7C15ull^(u64)(x>>64)*0xC2B2AE3D27D4EB4Full)>>48); u32 q=lp[h]; if(q<t&&pa[q]==x) return; pa[t]=x; lp[h]=t;
    p=(u128)3<<(2*g+2)|x<<2|3; y=0; f=0; for(int i=g-1;i>=0;i--){ u8 v=T[(u32)(p>>(2*i))&63]; y=y<<2|(v&3); f|=v; } if(f&(H|F)) break; x=y; t++; }
  int early=t+1<2*g-2; if((f&F)&&((f&K)||early)) return; if(!(f&H)){ done(g,t+1,dep); return; }
  SPLIT int k=0; if(ORD){ for(int i=0;i<g;i++){ k=(u32)(p>>(2*i))&63; if(T[k]&H) break; } } else for(int i=g-1;i>=0;i--){ k=(u32)(p>>(2*i))&63; if(T[k]&H) break; }
  TRY(sg(g,x,t,dep+1)) }
static void line(int g,int dep){ if(g==2) s2(1<<2,0,dep); else if(g==3) s3(1<<4,0,dep); else if(g==4) s4(1<<6,0,dep); else if(g==5) s5(1<<8,0,dep); else sg(g,(u128)1<<(2*g-2),0,dep); }
int main(int ac,char**av){ G=atoi(av[1]); part=atoi(av[2]); parts=atoi(av[3]); SD=atoi(av[4]); ORD=atoi(av[5]); if(parts==1) SD=-1;
  memset(lpos,255,sizeof lpos); for(int k=0;k<64;k++) T[k]=H; for(int k=0;k<64;k++) set(k,H); set(0,0|K); set(3,0|K);   // quiet stays quiet, also next to the right border
  line(2,0); u64 n=0; for(int g=2;g<=G;g++) n+=nodes[g]; printf("fin G %d order %d split %d part %d/%d blk %llu nodes %llu |",G,ORD,SD,part,parts,(unsigned long long)blk,(unsigned long long)n); for(int g=2;g<=G;g++) if(nodes[g]) printf(" %d:%llu",g,(unsigned long long)nodes[g]);
  printf(" | good"); for(int g=2;g<=G;g++) for(int h=0;h<48;h++) if(cnt[g][h]) printf(" %d,%d:%llu",g,h,(unsigned long long)cnt[g][h]); printf("\n"); return 0; }
