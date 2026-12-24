// zero.cpp: exact search. Input lines: "n p1 p2 ... p_{n-1} | v" parent list (0-indexed, vertex i has parent p_i < i), target v gets label 0.
// Decides existence of graceful labeling with f(v)=0. Places edge lengths q,q-1,... downwards (standard backtracking), node limit.
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <set>
#include <cstdlib>
using namespace std;
int n,q; vector<vector<int>> adj; vector<int> lab, at; vector<char> usedE; long long nodes, lim;
vector<int> canon; // orbit pruning: twin leaves
bool rec(int d){ // all lengths > d realised, find length d
  if(d==0) return true;
  if(++nodes>lim) throw 1;
  // choose pair (a,a+d)
  for(int a=0;a+d<=q;a++){int b=a+d; int u=at[a],w=at[b];
    if(u>=0&&w>=0) continue; // both placed: if adjacent, length would be auto-registered
    if(u<0&&w<0) continue; // connected growth from 0: component of large edges need not be connected; handled below
    int x=u>=0?u:w; int y=u>=0?b:a; // place a neighbour of x at y
    set<int> seen;
    for(int z:adj[x]) if(lab[z]<0){ if(!seen.insert(canon[z]).second) continue;
      // check the other labelled neighbours of z give unused distinct lengths < d
      bool ok=true; vector<int> add; add.push_back(d); usedE[d]=1;
      for(int t:adj[z]) if(t!=x&&lab[t]>=0){int L=abs(lab[t]-y); if(usedE[L]){ok=false;break;} usedE[L]=1;add.push_back(L);}
      if(ok){lab[z]=y;at[y]=z; int nd=d; while(nd>0&&usedE[nd])nd--; bool r=rec(nd); if(r) return true; lab[z]=-1;at[y]=-1;}
      for(int L:add) usedE[L]=0;
    }}
  // both unplaced endpoints
  for(int a=0;a+d<=q;a++){int b=a+d; if(at[a]>=0||at[b]>=0) continue;
    for(int x=0;x<n;x++) if(lab[x]<0) for(int z:adj[x]) if(lab[z]<0){
      bool ok=true; vector<int> add; add.push_back(d); usedE[d]=1;
      for(int t:adj[x]) if(ok&&lab[t]>=0){int L=abs(lab[t]-a); if(usedE[L]){ok=false;break;} usedE[L]=1;add.push_back(L);}
      for(int t:adj[z]) if(ok&&lab[t]>=0){int L=abs(lab[t]-b); if(usedE[L]){ok=false;break;} usedE[L]=1;add.push_back(L);}
      if(ok){lab[x]=a;at[a]=x;lab[z]=b;at[b]=z; int nd=d; while(nd>0&&usedE[nd])nd--; bool r=rec(nd); if(r) return true; lab[x]=lab[z]=-1;at[a]=at[b]=-1;}
      for(int L:add) usedE[L]=0;
    }}
  return false;}
int main(int c,char**v){lim=c>1?atoll(v[1]):50000000; bool pr=c>2; string s; while(getline(cin,s)){istringstream is(s); is>>n;q=n-1;adj.assign(n,{});vector<int>p(n,-1);for(int i=1;i<n;i++){is>>p[i];adj[i].push_back(p[i]);adj[p[i]].push_back(i);} int t; is>>t;
  lab.assign(n,-1);at.assign(n,-1);usedE.assign(n+1,0);canon.resize(n);
  for(int i=0;i<n;i++){canon[i]=i; if(adj[i].size()==1&&i!=t){int w=adj[i][0]; for(int j=0;j<i;j++) if(j!=t&&adj[j].size()==1&&adj[j][0]==w){canon[i]=canon[j];break;}}}
  lab[t]=0;at[0]=t;nodes=0;string r; try{r=rec(q)?"YES":"NO";}catch(int){r="LIMIT";}
  cout<<r<<" "<<s; if(pr&&r=="YES"){cout<<" :"; for(int x:lab)cout<<" "<<x;} cout<<"\n";}}
