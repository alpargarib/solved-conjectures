// K_{A,B} minus disjoint bicliques: blocks (r_i,s_i); a vertex of A in block i is adjacent to all B-vertices outside block i.
// Decides / counts odd-graceful labelings (0 on side A) up to twins and permutation of equal blocks. Graph must be connected.
// stdin: lines "k r1 s1 ... rk sk"; argv: nodelimit countall(0/1)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
using namespace std; typedef unsigned long long u64;
int k,r[40],s[40],ty[40],fa[40],fb[40],nA,nB,q,L; int at[700]; bool used[700]; struct P{int x,b;}; P As[40],Bs[40]; int na,nb; u64 nodes,lim,sols; bool all_; bool stop_;
bool pA(int b,int x){for(int m=0;m<nb;m++)if(Bs[m].b!=b){int d=abs(x-Bs[m].x);if(used[d]){for(int j=0;j<m;j++)if(Bs[j].b!=b)used[abs(x-Bs[j].x)]=0;return 0;}used[d]=1;}As[na++]={x,b};fa[b]++;at[x]=b;return 1;}
void uA(){P p=As[--na];fa[p.b]--;at[p.x]=-1;for(int j=0;j<nb;j++)if(Bs[j].b!=p.b)used[abs(p.x-Bs[j].x)]=0;}
bool pB(int b,int x){for(int m=0;m<na;m++)if(As[m].b!=b){int d=abs(x-As[m].x);if(used[d]){for(int j=0;j<m;j++)if(As[j].b!=b)used[abs(x-As[j].x)]=0;return 0;}used[d]=1;}Bs[nb++]={x,b};fb[b]++;at[x]=b;return 1;}
void uB(){P p=Bs[--nb];fb[p.b]--;at[p.x]=-1;for(int j=0;j<na;j++)if(As[j].b!=p.b)used[abs(p.x-As[j].x)]=0;}
bool ok(int b){ if(fa[b]||fb[b])return true; for(int j=0;j<b;j++)if(ty[j]==ty[b]&&!fa[j]&&!fb[j])return false; return true;}
void rec(int d){ if(++nodes>lim){stop_=true;return;} while(d>0&&used[d])d-=2;
  if(d<0){if(na==nA&&nb==nB){sols++;if(!all_)stop_=true;}return;} if(na==nA&&nb==nB)return;
  for(int x=0;x+d<=L&&!stop_;x++){int y=x+d,e=(x&1)?y:x,o=(x&1)?x:y;bool a=at[e]>=0,b=at[o]>=0;if(a&&b)continue;
    if(a){for(int j=0;j<k&&!stop_;j++)if(j!=at[e]&&fb[j]<s[j]&&ok(j)&&pB(j,o)){rec(d-2);if(stop_&&sols&&!all_)return;uB();}}
    else if(b){for(int i=0;i<k&&!stop_;i++)if(i!=at[o]&&fa[i]<r[i]&&ok(i)&&pA(i,e)){rec(d-2);if(stop_&&sols&&!all_)return;uA();}}
    else for(int i=0;i<k&&!stop_;i++)if(fa[i]<r[i]&&ok(i)&&pA(i,e)){for(int j=0;j<k&&!stop_;j++)if(j!=i&&fb[j]<s[j]&&ok(j)&&pB(j,o)){rec(d-2);if(stop_&&sols&&!all_)return;uB();}uA();}}}
int main(int c,char**v){lim=strtoull(v[1],0,10);all_=c>2&&atoi(v[2]);
 while(scanf("%d",&k)==1){nA=nB=q=na=nb=0;string nm;for(int i=0;i<k;i++){scanf("%d %d",r+i,s+i);ty[i]=r[i]*50+s[i];nA+=r[i];nB+=s[i];fa[i]=fb[i]=0;nm+="("+to_string(r[i])+","+to_string(s[i])+")";}
  for(int i=0;i<k;i++)q+=r[i]*(nB-s[i]);L=2*q-1;memset(at,-1,sizeof at);memset(used,0,sizeof used);nodes=sols=0;stop_=false;
  for(int i=0;i<k&&!stop_;i++)if(r[i]&&ok(i)&&pA(i,0)){for(int j=0;j<k&&!stop_;j++)if(j!=i&&s[j]&&ok(j)&&pB(j,L)){rec(L-2);if(stop_&&sols&&!all_)break;uB();}if(stop_&&sols&&!all_)break;uA();}
  printf("%s v=%d+%d q=%d %s nodes=%llu sols=%llu\n",stop_&&!sols?"UNKNOWN":sols?"YES":"NO",nA,nB,q,nm.c_str(),nodes,sols);fflush(stdout);}}
