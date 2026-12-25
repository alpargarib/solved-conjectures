// Crown graph K_{n,n} minus perfect matching (a_i ~ b_j iff i!=j), q=n(n-1). Exhaustive count of odd-graceful labelings
// up to index permutation, normalised so 0 is on side A (the map x->2q-1-x with sides swapped gives the rest).
// Connected => A-values even, B-values odd. Labels realised in decreasing order. Untouched indices are interchangeable.
// usage: crown n [part parts depth] : splits the tree at the given depth (node counter mod parts) for parallel runs
#include <cstdio>
#include <cstdlib>
#include <cstring>
typedef unsigned long long u64;
int n,q,L; int va[20],vb[20]; signed char at[600]; bool used[600]; int touched; // indices 0..touched-1 have a or b placed
u64 nodes,sols; int part=0,parts=1,sd=0; u64 cnt=0;
int As[20],na,Bs[20],nb; // placed indices
bool placeA(int i,int x){ for(int k=0;k<nb;k++){int j=Bs[k]; if(j==i)continue; int d=abs(x-vb[j]); if(used[d]){ for(int m=0;m<k;m++)if(Bs[m]!=i)used[abs(x-vb[Bs[m]])]=false; return false;} used[d]=true;} va[i]=x;at[x]=i;As[na++]=i;return true;}
void unA(int i){na--;int x=va[i];at[x]=-1;va[i]=-1;for(int k=0;k<nb;k++)if(Bs[k]!=i)used[abs(x-vb[Bs[k]])]=false;}
bool placeB(int i,int x){ for(int k=0;k<na;k++){int j=As[k]; if(j==i)continue; int d=abs(x-va[j]); if(used[d]){ for(int m=0;m<k;m++)if(As[m]!=i)used[abs(x-va[As[m]])]=false; return false;} used[d]=true;} vb[i]=x;at[x]=i;Bs[nb++]=i;return true;}
void unB(int i){nb--;int x=vb[i];at[x]=-1;vb[i]=-1;for(int k=0;k<na;k++)if(As[k]!=i)used[abs(x-va[As[k]])]=false;}
void rec(int d,int dep){ if(dep==sd&&parts>1&&(int)(cnt++%parts)!=part)return; nodes++;
  while(d>0&&used[d])d-=2;
  if(d<0){ if(na==n&&nb==n){sols++; if(sols<=3){printf("SOL n=%d A:",n);for(int i=0;i<n;i++)printf(" %d",va[i]);printf(" B:");for(int i=0;i<n;i++)printf(" %d",vb[i]);puts("");fflush(stdout);}} return;}
  if(na==n&&nb==n)return;
  for(int x=0;x+d<=L;x++){int y=x+d; int e=(x&1)?y:x,o=(x&1)?x:y; int a=at[e],b=at[o]; // e even -> A, o odd -> B
    if(a>=0&&b>=0)continue; // both occupied: partner pair (else label would be used)
    if(a>=0){ if(nb==n)continue; for(int j=0;j<=touched&&j<n;j++)if(j!=a&&vb[j]<0&&placeB(j,o)){int t=touched;if(j==t)touched++;rec(d-2,dep+1);touched=t;unB(j);} }
    else if(b>=0){ if(na==n)continue; for(int i=0;i<=touched&&i<n;i++)if(i!=b&&va[i]<0&&placeA(i,e)){int t=touched;if(i==t)touched++;rec(d-2,dep+1);touched=t;unA(i);} }
    else { if(na==n||nb==n)continue; for(int i=0;i<=touched&&i<n;i++)if(va[i]<0&&placeA(i,e)){int t=touched;if(i==t)touched++;
        for(int j=0;j<=touched&&j<n;j++)if(j!=i&&vb[j]<0&&placeB(j,o)){int t2=touched;if(j==t2)touched++;rec(d-2,dep+1);touched=t2;unB(j);} touched=t;unA(i);} }
  } }
int main(int c,char**v){n=atoi(v[1]);if(c>4){part=atoi(v[2]);parts=atoi(v[3]);sd=atoi(v[4]);}q=n*(n-1);L=2*q-1;memset(at,-1,sizeof at);memset(va,-1,sizeof va);memset(vb,-1,sizeof vb);
  touched=2; placeA(0,0); placeB(1,L); rec(L-2,1); printf("n=%d part %d/%d classes=%llu nodes=%llu\n",n,part,parts,sols,nodes);}
