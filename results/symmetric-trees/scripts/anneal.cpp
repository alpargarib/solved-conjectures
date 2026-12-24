// anneal.cpp: finds graceful labelings with f(t)=0 (YES is verified; FAIL means not found). input as zero.cpp; arg: seconds per case
#include <iostream>
#include <sstream>
#include <vector>
#include <random>
#include <cmath>
#include <chrono>
#include <algorithm>
#include <numeric>
#include <string>
using namespace std;
int main(int c,char**v){ double secs=atof(v[1]); mt19937_64 R(7); string s; while(getline(cin,s)){ istringstream is(s); int n;is>>n; vector<int>p(n,-1);vector<vector<int>>adj(n);for(int i=1;i<n;i++){is>>p[i];adj[i].push_back(p[i]);adj[p[i]].push_back(i);} int t;is>>t;
  vector<int>f(n);bool ok=false;auto t0=chrono::steady_clock::now();
  while(!ok&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){ iota(f.begin(),f.end(),0);shuffle(f.begin(),f.end(),R);for(int i=0;i<n;i++)if(f[i]==0){swap(f[i],f[t]);break;}
   vector<int>cnt(n,0);for(int i=1;i<n;i++)cnt[abs(f[i]-f[p[i]])]++;int miss=0;for(int d=1;d<n;d++)miss+=!cnt[d];double T=0.7;
   for(int it=0;it<150000&&!ok;it++){T=max(0.14,T*0.99997);int a=R()%n,b=R()%n;if(a==b||a==t||b==t)continue;int old=miss;
     auto mv=[&](int A,int B){for(int z:adj[A])if(z!=B){int o=abs(f[A]-f[z]),w=abs(f[B]-f[z]);if(--cnt[o]==0)miss++;if(cnt[w]++==0)miss--;}for(int z:adj[B])if(z!=A){int o=abs(f[B]-f[z]),w=abs(f[A]-f[z]);if(--cnt[o]==0)miss++;if(cnt[w]++==0)miss--;}};
     auto un=[&](int A,int B){for(int z:adj[A])if(z!=B){int o=abs(f[A]-f[z]),w=abs(f[B]-f[z]);if(--cnt[w]==0)miss++;if(cnt[o]++==0)miss--;}for(int z:adj[B])if(z!=A){int o=abs(f[B]-f[z]),w=abs(f[A]-f[z]);if(--cnt[w]==0)miss++;if(cnt[o]++==0)miss--;}};
     mv(a,b);if(miss<=old||exp((old-miss)/T)>(R()%1000003)/1000003.0){swap(f[a],f[b]);if(!miss)ok=true;}else un(a,b);} }
  if(ok){vector<char>u(n,0),w(n,0);for(int i=0;i<n;i++)w[f[i]]=1;for(int i=1;i<n;i++)u[abs(f[i]-f[p[i]])]=1;for(int i=0;i<n;i++)if(!w[i]||(i&&!u[i]))ok=false;if(f[t])ok=false;}
  cout<<(ok?"YES ":"FAIL ")<<s<<endl;}}
