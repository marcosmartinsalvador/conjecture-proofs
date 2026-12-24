// maximal Kempe-closed subset of the complement of Phi(D); k<=9 (10 with 256-bit masks)
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned short u16; typedef long long ll;
int k; 
struct Key{u16 m[6];};
static inline void cs(u16&a,u16&b){u16 x=min(a,b),y=max(a,b);a=x;b=y;}
static inline u64 packsort(u16*m){cs(m[0],m[5]);cs(m[1],m[3]);cs(m[2],m[4]);cs(m[1],m[2]);cs(m[3],m[4]);cs(m[0],m[3]);cs(m[2],m[5]);cs(m[0],m[1]);cs(m[2],m[3]);cs(m[4],m[5]);cs(m[1],m[2]);cs(m[3],m[4]);
 u64 r=0;for(int i=0;i<6;i++)r=r*1024+m[i];return r;}
vector<u64> keys; vector<unsigned> tab; u64 tmask;
static inline u64 hsh(u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;return x;}
void build(){u64 s=1;while(s<keys.size()*2)s<<=1;tab.assign(s,UINT_MAX);tmask=s-1;for(size_t i=0;i<keys.size();i++){u64 h=hsh(keys[i])&tmask;while(tab[h]!=UINT_MAX)h=(h+1)&tmask;tab[h]=i;}}
static inline unsigned find(u64 key){u64 h=hsh(key)&tmask;while(true){unsigned t=tab[h];if(t==UINT_MAX){fprintf(stderr,"missing key\n");abort();}if(keys[t]==key)return t;h=(h+1)&tmask;}}
void unpack(u64 x,u16*m){for(int i=5;i>=0;i--){m[i]=x&1023;x>>=10;}}
void gen(){vector<u64> cur={0};for(int i=0;i<k-1;i++){vector<u64> nx;nx.reserve(cur.size()*8);u16 m[6],z[6];for(u64 c:cur){unpack(c,m);for(int a=0;a<6;a++){if(a&&m[a]==m[a-1])continue;for(int b=a+1;b<6;b++){if(b>a+1&&m[b]==m[b-1])continue;memcpy(z,m,12);z[a]|=1<<i;z[b]|=1<<i;nx.push_back(packsort(z));}}}
  sort(nx.begin(),nx.end());nx.erase(unique(nx.begin(),nx.end()),nx.end());cur.swap(nx);}
 u16 m[6];for(u64 c:cur){unpack(c,m);int w=0,cnt=0;for(int a=0;a<6;a++)if((__builtin_popcount(m[a])^k)&1){cnt++;m[a]|=1<<(k-1);}if(cnt==2)keys.push_back(packsort(m));}
 sort(keys.begin(),keys.end());keys.erase(unique(keys.begin(),keys.end()),keys.end());}
struct Pole{int nv;vector<pair<int,int>> e;vector<int> d;};
int PA[15],PB[15],pid[6][6],pms[15][3];
void init(){int n=0;for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){PA[n]=a;PB[n]=b;pid[a][b]=pid[b][a]=n++;}
 int m=0;for(int b=1;b<6;b++){vector<int> r;for(int c=1;c<6;c++)if(c!=b)r.push_back(c);for(int j=1;j<4;j++){int o[2],q=0;for(int t=1;t<4;t++)if(t!=j)o[q++]=r[t];pms[m][0]=pid[0][b];pms[m][1]=pid[r[0]][r[j]];pms[m][2]=pid[o[0]][o[1]];m++;}}}
template<class F> void colour(const Pole&P,F f){ // calls f(type id); returns when f returns false
 int m=P.e.size(),kk=P.d.size();vector<int> lab(m+kk,-1);vector<vector<int>> inc(P.nv);
 for(int i=0;i<m;i++){inc[P.e[i].first].push_back(i);inc[P.e[i].second].push_back(i);}for(int p=0;p<kk;p++)if(P.d[p]>=0)inc[P.d[p]].push_back(m+p);
 vector<pair<int,int>> fr;for(int p=0;p<kk;p++)if(P.d[p]<0){int j=-1-P.d[p];if(p<j)fr.push_back({p,j});}
 // order vertices: greedy most labelled neighbours
 vector<int> ord;vector<char> used(P.nv,0),el(m+kk,0);for(int s=0;s<P.nv;s++){int b=-1,bc=-1;for(int v=0;v<P.nv;v++)if(!used[v]){int c=0;for(int e:inc[v])c+=el[e];if(c>bc)bc=c,b=v;}used[b]=1;ord.push_back(b);for(int e:inc[b])el[e]=1;}
 bool stop=false;
 function<void(int)> rec=[&](int s){if(stop)return;if(s==P.nv){function<void(int,int)> r2=[&](int t,int first){if(stop)return;if(t==(int)fr.size()){u16 z[6]={0};for(int p=0;p<kk;p++){z[PA[lab[m+p]]]|=1<<p;z[PB[lab[m+p]]]|=1<<p;}if(!f(find(packsort(z))))stop=true;return;}for(int l=0;l<(first?1:15);l++){lab[m+fr[t].first]=lab[m+fr[t].second]=l;r2(t+1,0);}};r2(0,P.nv==0);return;}
  int v=ord[s];static const int pr[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  for(int t=0;t<15;t++){for(int qq=0;qq<6;qq++){auto&q=pr[qq];int sv[3];bool ok=true;for(int j=0;j<3;j++){sv[j]=lab[inc[v][j]];if(sv[j]>=0&&sv[j]!=pms[t][q[j]])ok=false;}if(!ok)continue;for(int j=0;j<3;j++)lab[inc[v][j]]=pms[t][q[j]];rec(s+1);for(int j=0;j<3;j++)lab[inc[v][j]]=sv[j];if(s==0)break;}if(s==0)break;}};
 rec(0);}
vector<unsigned char> alive,dirty;
// routing data per |E|: classes of even subsets of [n] mod complement, indexed by the subset without element n-1... index = bits of elements 1..n-2 with elt parity fix by element n-1 & not containing element 0
struct RT{int n;int ncls;vector<int> sub;/*class->mask on [n]*/vector<vector<int>> span;/*pairing -> classes*/vector<u64> spm;};
RT rt[11];
void mkrt(){for(int n=0;n<=10;n+=2){RT&r=rt[n];r.n=n;if(n==0){r.ncls=1;r.sub={0};r.span={{0}};r.spm={1};continue;}
  r.ncls=1<<(n-2);r.sub.resize(r.ncls);map<int,int> id;for(int c=0;c<r.ncls;c++){int s=c<<1;if(__builtin_popcount(s)&1)s|=1<<(n-1);r.sub[c]=s;id[s]=c;}
  function<void(int,vector<int>)> g=[&](int rem,vector<int> bl){if(!rem){vector<int> sp;u64 M=0;int nb=bl.size();for(int m=0;m<(1<<(nb-1));m++){int s=0;for(int t=0;t<nb-1;t++)if(m>>t&1)s^=bl[t+1];/*bl[0] contains element 0: skip it by complement*/if(s&1)abort();sp.push_back(id.at(s));if(id.at(s)<64)M|=1ULL<<id.at(s);}r.span.push_back(sp);r.spm.push_back(M);return;}int a=__builtin_ctz(rem);for(int b=a+1;b<n;b++)if(rem>>b&1){auto z=bl;z.push_back((1<<a)|(1<<b));g(rem&~(1<<a)&~(1<<b),z);}};g((1<<n)-1,{});}}
static inline int expand(int sub,const int*el,int n){int r=0;for(int i=0;i<n;i++)if(sub>>i&1)r|=1<<el[i];return r;}
bool okpi(const u16*m,const int*pi,vector<unsigned>*nb){ // pi: colours a,b,c,d,e,f
 int E[3],n[3],el[3][10];for(int j=0;j<3;j++){E[j]=m[pi[2*j]]^m[pi[2*j+1]];n[j]=0;for(int i=0;i<k;i++)if(E[j]>>i&1)el[j][n[j]++]=i;}
 int o[3]={0,1,2};sort(o,o+3,[&](int x,int y){return n[x]<n[y];}); // largest last as bitmask
 const RT&A=rt[n[o[0]]],&B=rt[n[o[1]]],&C=rt[n[o[2]]];
 int xa[64],xb[64],xc[64];for(int i=0;i<A.ncls;i++)xa[i]=expand(A.sub[i],el[o[0]],A.n);for(int i=0;i<B.ncls;i++)xb[i]=expand(B.sub[i],el[o[1]],B.n);for(int i=0;i<C.ncls;i++)xc[i]=expand(C.sub[i],el[o[2]],C.n);
 int a0=pi[2*o[0]],a1=pi[2*o[0]+1],b0=pi[2*o[1]],b1=pi[2*o[1]+1],c0=pi[2*o[2]],c1=pi[2*o[2]+1];
 static thread_local u64 T[64*64];
 if(nb){for(int i=0;i<A.ncls;i++)for(int j=0;j<B.ncls;j++)for(int l=0;l<C.ncls;l++){u16 z[6]={u16(m[a0]^xa[i]),u16(m[a1]^xa[i]),u16(m[b0]^xb[j]),u16(m[b1]^xb[j]),u16(m[c0]^xc[l]),u16(m[c1]^xc[l])};nb->push_back(find(packsort(z)));}return true;}
 // first row single check: s2 = s3 = 0 etc not separated
 for(int i=0;i<A.ncls;i++)for(int j=0;j<B.ncls;j++){u64 M=0;for(int l=0;l<C.ncls;l++){u16 z[6]={u16(m[a0]^xa[i]),u16(m[a1]^xa[i]),u16(m[b0]^xb[j]),u16(m[b1]^xb[j]),u16(m[c0]^xc[l]),u16(m[c1]^xc[l])};if(alive[find(packsort(z))])M|=1ULL<<l;}T[i*B.ncls+j]=M;}
 for(auto&sa:A.span){for(auto&sb:B.span){u64 M=~0ULL;for(int i:sa){for(int j:sb)M&=T[i*B.ncls+j];if(!M)break;}if(!M)continue;for(u64 q:C.spm)if((M&q)==q)return true;}}
 return false;}
int PI[15][6]; bool SP=false;
static bool okpair(const u16*m,int a,int b,vector<unsigned>*nb){int E=m[a]^m[b];int el[10],n=0;for(int i=0;i<k;i++)if(E>>i&1)el[n++]=i;if(n<2)return true;const RT&A=rt[n];u16 z[6];
 if(nb){for(int c=1;c<A.ncls;c++){int x=expand(A.sub[c],el,n);memcpy(z,m,12);z[a]^=x;z[b]^=x;nb->push_back(find(packsort(z)));}return true;}
 static thread_local vector<u64> M(4);int W=(A.ncls+63)/64;for(int w=0;w<W;w++)M[w]=0;
 for(int c=0;c<A.ncls;c++){int x=expand(A.sub[c],el,n);memcpy(z,m,12);z[a]^=x;z[b]^=x;if(alive[find(packsort(z))])M[c>>6]|=1ULL<<(c&63);}
 if(A.ncls<=64){for(u64 q:A.spm)if((M[0]&q)==q)return true;return false;}
 for(auto&sp:A.span){bool ok=true;for(int c:sp)if(!(M[c>>6]>>(c&63)&1)){ok=false;break;}if(ok)return true;}
 return false;}

bool good(unsigned t){u16 m[6];unpack(keys[t],m);
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){if(m[a]==m[b])continue;if(!okpair(m,a,b,nullptr))return false;}
 if(SP)return true;
 // skip symmetric perfect matchings
 set<vector<u16>> seen;
 for(int q=0;q<15;q++){vector<pair<u16,u16>> v;for(int j=0;j<3;j++){u16 a=m[PI[q][2*j]],b=m[PI[q][2*j+1]];v.push_back({min(a,b),max(a,b)});}sort(v.begin(),v.end());vector<u16> w;for(auto&x:v){w.push_back(x.first);w.push_back(x.second);}if(!seen.insert(w).second)continue;if(!okpi(m,PI[q],nullptr))return false;}
 return true;}
Pole parse(const string&s0){string s=s0.substr(0,s0.find('#'));Pole P;stringstream ss(s);string a;getline(ss,a,';');P.nv=stoi(a);getline(ss,a,';');{stringstream t(a);string x;while(getline(t,x,','))if(!x.empty()){int u,v;sscanf(x.c_str(),"%d-%d",&u,&v);P.e.push_back({u,v});}}getline(ss,a,';');{stringstream t(a);string x;while(getline(t,x,',')){if(x[0]=='e')P.d.push_back(-1-stoi(x.substr(1)));else P.d.push_back(stoi(x));}}return P;}
int main(int argc,char**argv){k=atoi(argv[1]);bool full=argc>2&&atoi(argv[2]);init();mkrt();SP=getenv("SP")!=nullptr;for(int q=0;q<15;q++)for(int j=0;j<3;j++){PI[q][2*j]=PA[pms[q][j]];PI[q][2*j+1]=PB[pms[q][j]];}
 double t0=omp_get_wtime();gen();build();size_t nt=keys.size();fprintf(stderr,"k=%d types %zu gen %.1fs\n",k,nt,omp_get_wtime()-t0);
 vector<string> xs;vector<Pole> XP;{ifstream f(getenv("XF")?string(getenv("XF")):"p"+to_string(k)+".txt");string l;while(getline(f,l))if(!l.empty()){xs.push_back(l);XP.push_back(parse(l));}}
 vector<vector<unsigned>> XT(xs.size());
 #pragma omp parallel for schedule(dynamic)
 for(size_t i=0;i<xs.size();i++){vector<unsigned>&v=XT[i];colour(XP[i],[&](unsigned t){v.push_back(t);return true;});sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
 fprintf(stderr,"X types done %.1fs\n",omp_get_wtime()-t0);
 string line;while(getline(cin,line)){if(line.empty())continue;string nm;size_t h=line.find('|');if(h!=string::npos){nm=line.substr(0,h);line=line.substr(h+1);}Pole D=parse(line);double t1=omp_get_wtime();
  alive.assign(nt,1);dirty.assign(nt,1);size_t nd=0;colour(D,[&](unsigned t){if(alive[t]){alive[t]=0;nd++;}return true;});
  size_t na=nt-nd;int r=0;string red;size_t mn=0;bool done=false;
  auto chk=[&](){mn=SIZE_MAX;int cnt=0;for(size_t i=0;i<xs.size();i++){if(XP[i].nv>=D.nv)continue;size_t c=0;for(unsigned t:XT[i])c+=alive[t];mn=min(mn,c);if(!c){cnt++;if(red.empty())red=xs[i];}}return cnt;};
  int cnt=chk();
  while(!cnt||full){r++;vector<unsigned> kill;
   #pragma omp parallel
   {vector<unsigned> kl;
   #pragma omp for schedule(dynamic,64)
   for(size_t t=0;t<nt;t++)if(alive[t]&&dirty[t]){dirty[t]=0;if(!good(t)){alive[t]=0;kl.push_back(t);}}
   #pragma omp critical
   kill.insert(kill.end(),kl.begin(),kl.end());}
   if(kill.empty())break;na-=kill.size();
   if(kill.size()>nt/40){fill(dirty.begin(),dirty.end(),1);}
   else{
   #pragma omp parallel for schedule(dynamic,16)
   for(size_t i=0;i<kill.size();i++){vector<unsigned> nb;u16 m[6];unpack(keys[kill[i]],m);if(SP){nb.clear();for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(m[a]!=m[b])okpair(m,a,b,&nb);for(unsigned x:nb)dirty[x]=1;}else for(int q=0;q<15;q++){nb.clear();okpi(m,PI[q],&nb);for(unsigned x:nb)dirty[x]=1;}}}
   cnt=chk();if(getenv("V")){printf("  round %d alive %zu min common %zu  %.1fs\n",r,na,mn,omp_get_wtime()-t1);fflush(stdout);}}
  if(SP&&!cnt&&getenv("TG")){int maxc=atoi(getenv("TG"));bool ch=true;int it=0;
   while((!cnt||full)&&ch){ch=false;it++;set<unsigned> cand;for(size_t i=0;i<xs.size();i++){if(XP[i].nv>=D.nv)continue;vector<unsigned> l;for(unsigned t:XT[i])if(alive[t])l.push_back(t);if((int)l.size()<=maxc)cand.insert(l.begin(),l.end());}
    vector<unsigned> cv(cand.begin(),cand.end()),kl;SP=false;
    #pragma omp parallel for schedule(dynamic,1)
    for(size_t i=0;i<cv.size();i++)if(!good(cv[i])){
     #pragma omp critical
     kl.push_back(cv[i]);}
    SP=true;printf("  targeted %d: %zu candidates, %zu killed %.1fs\n",it,cv.size(),kl.size(),omp_get_wtime()-t1);fflush(stdout);
    if(kl.empty()){ if(!getenv("ALLF"))break; // one full round over everything
      SP=false;vector<unsigned> kk;
      #pragma omp parallel for schedule(dynamic,64)
      for(size_t t=0;t<nt;t++)if(alive[t]&&!good(t)){
       #pragma omp critical
       {kk.push_back(t);alive[t]=0;}}
      SP=true;kl=kk;printf("  full round killed %zu %.1fs\n",kl.size(),omp_get_wtime()-t1);fflush(stdout);if(kl.empty())break;}
    ch=true;for(unsigned t:kl)alive[t]=0;
    while(!kl.empty()){ // propagate single-pair closure
     fill(dirty.begin(),dirty.end(),0);
     #pragma omp parallel for schedule(dynamic,16)
     for(size_t i=0;i<kl.size();i++){vector<unsigned> nb;u16 m[6];unpack(keys[kl[i]],m);for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(m[a]!=m[b])okpair(m,a,b,&nb);for(unsigned x:nb)dirty[x]=1;}
     kl.clear();
     #pragma omp parallel for schedule(dynamic,64)
     for(size_t t=0;t<nt;t++)if(alive[t]&&dirty[t]&&!good(t)){
      #pragma omp critical
      kl.push_back(t);}
     for(unsigned t:kl)alive[t]=0;}
    na=0;for(auto c:alive)na+=c;cnt=chk();printf("   alive %zu min common %zu %.1fs\n",na,mn,omp_get_wtime()-t1);fflush(stdout);}}
  if(getenv("LISTX")){for(size_t i=0;i<xs.size();i++){if(XP[i].nv>=D.nv)continue;size_t c=0;for(unsigned t:XT[i])c+=alive[t];if(c<=(size_t)atoi(getenv("LISTX")))printf("  X %s : %zu\n",xs[i].c_str(),c);}}
  printf("%s %s nv=%d Phi=%zu/%zu rounds=%d alive=%zu %s mincommon=%zu %s  (%.1fs)\n",nm.c_str(),line.c_str(),D.nv,nd,nt,r,na,cnt?"REDUCIBLE":"not",mn,red.c_str(),omp_get_wtime()-t1);fflush(stdout);}
}
