// Normality measure of prefixes of one Pascal necklace block (Levin), exact:
// max over k <= m, words W of length k, prefixes M of |#{starts n < M reading W} - M/2^k|, compared with m.
// Digit i of word n: z_i + sum_j n_j [i&j=0]. mode 0: z = 0; mode 1: z such that the last word (n = all ones) is 0...01; mode 2: random z
// usage: normmeas m maxwords mode seed      (m a power of two; the first maxwords words are read)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64;
int main(int argc,char**argv){
  int m=atoi(argv[1]); long T=atol(argv[2]); int mode=atoi(argv[3]); srandom(atoi(argv[4])); if(T>(1L<<m)) T=1L<<m;
  u64 full=(m==64)?~0ULL:(1ULL<<m)-1; u64 col[64]; int z[64];
  for(int i=0;i<m;i++){ col[i]=0; for(int j=0;j<m;j++) if((i&j)==0) col[i]|=1ULL<<j; }
  for(int i=0;i<m;i++){ int last=__builtin_popcountll(col[i]&full)&1; z[i]= mode==0?0: mode==1? last^(i==m-1): (int)(random()>>5&1); }
  long L=T*m; unsigned char*s=malloc(L+2*m+2); long p=0;
  for(long n=0;n<T+2;n++) for(int i=0;i<m;i++) s[p++]=(__builtin_popcountll(col[i]&((u64)n&full))^z[i])&1;
  double best=0; int bk=0;
  for(int k=1;k<=m && (1L<<k)<=L;k++){ long W=1L<<k; int*c=calloc(W,4); double mx=0; u64 w=0; for(int i=0;i<k-1;i++) w=w<<1|s[i];
    // error just before a hit (low) and just after (high)
    for(long n=0;n<L;n++){ w=((w<<1)|s[n+k-1])&(W-1); double lo=(double)n/W-c[w]; c[w]++; double hi=c[w]-(double)(n+1)/W; if(lo>mx)mx=lo; if(hi>mx)mx=hi; }
    for(long u=0;u<W;u++){ double lo=(double)L/W-c[u]; if(lo>mx)mx=lo; }
    if(mx>best){best=mx;bk=k;} free(c); }
  printf("m=%d words=%ld (N=2^%.1f) mode=%d: measure %.2f at k=%d, /m %.3f, /log2N %.3f\n",m,T,log2(L),mode,best,bk,best/m,best/log2(L));
}
