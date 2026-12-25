/* Independent check. Positions are decided from the outside in: step s fixes who sits at s and at L-s.
   After step s every pair at distance >= L-s is fixed, so every odd label >= L-s must occur exactly once, no label twice.
   Step s only has to test label L-s (larger ones were tested in earlier steps). Vertex 2i = a_i, 2i+1 = b_i; a_i~b_j iff i!=j.
   Side A sits on even positions, side B on odd ones (graph connected, all labels odd, 0 on side A).
   usage: crown_independent n [part parts depth] */
#include <stdio.h>
#include <stdlib.h>
static int n,q,L,part,parts=1,sd; static unsigned long long sols,nodes,split;
static int who[40],pos[40],m; static int hasA[20],hasB[20];
static int adjacent(int u,int v){return (u%2)!=(v%2) && (u/2)!=(v/2);}
static int c[700],dup; /* c[d] = number of edges with label d, dup = number of repeated labels */
static void upd(int s){ int j,d; for(j=0;j<m-1;j++)if(adjacent(who[m-1],who[j])){ d=abs(pos[m-1]-pos[j]); if(s>0){ if(c[d]++)dup++; } else if(--c[d])dup--; } }
static int good(int bound){ if(dup)return 0; if(bound<=L&&bound>0&&(bound&1)&&!c[bound])return 0; return 1; }
static void go(int step); 
static void fill(int step,int second){ int p=second?L-step:step,i,seenfresh=0;
  if(second==2){ if(m<=2*n && good(L-step)){ if(step==sd&&parts>1&&(int)(split++%parts)!=part)return; nodes++; go(step+1);} return; }
  fill(step,second+1);                                   /* leave p empty */
  for(i=0;i<n;i++){ int odd=p&1; if(odd?hasB[i]:hasA[i])continue;
    if(!hasA[i]&&!hasB[i]){ if(seenfresh)continue; seenfresh=1; }  /* untouched indices are interchangeable */
    if(odd)hasB[i]=1; else hasA[i]=1; who[m]=2*i+odd; pos[m]=p; m++; upd(1);
    if(second||good(L+2)) fill(step,second+1);
    upd(-1); m--; if(odd)hasB[i]=0; else hasA[i]=0; } }
static void go(int step){ if(2*step>L){ if(m==2*n)sols++; return; } fill(step,0); }
int main(int c,char**v){ n=atoi(v[1]); if(c>4){part=atoi(v[2]);parts=atoi(v[3]);sd=atoi(v[4]);} q=n*(n-1); L=2*q-1; go(0);
  printf("n=%d part %d/%d classes=%llu nodes=%llu\n",n,part,parts,sols,nodes); return 0; }
