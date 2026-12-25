#!/usr/bin/env python3
"""End-to-end check: build a decomposition of Circ(n,S) into <= (n-1)/2 cycles by the rule in the proof,
then verify it edge by edge. Two Hamilton cycles for a pair {s,t} are found by random 4-cycle switches
(this tests the Bermond-Favaron-Maheo theorem on the pairs used; it does not prove it).
usage: check.py MAXALL MAXPAIR MAXRANDOM"""
import sys, random
from math import gcd
from functools import lru_cache
from itertools import combinations
def cycles_of(adj):                      # adj: vertex -> two neighbours
    seen=set(); out=[]
    for v in adj:
        if v in seen: continue
        c=[v]; seen.add(v); p,x=v,adj[v][0]
        while x!=v:
            c.append(x); seen.add(x); a,b=adj[x]; p,x=x,(b if a==p else a)
        out.append(c)
    return out
def factor(m,s,t,col,k):                 # colour class k as adjacency lists
    adj={x:[] for x in range(m)}
    for x in range(m):
        for d,g in ((0,s),(1,t)):
            if col[d][x]==k: adj[x].append((x+g)%m); adj[(x+g)%m].append(x)
    return cycles_of(adj)
@lru_cache(None)
def two_ham(m,s,t):
    """Circ(m,{s,t}), gcd(s,t,m)=1, into two Hamilton cycles"""
    rng=random.Random(m*10**6+s*1000+t)
    for restart in range(200):
        col=[[0]*m,[1]*m]; cur=sum(len(factor(m,s,t,col,k)) for k in (0,1))
        for step in range(60*m):
            if cur==2: return [factor(m,s,t,col,k)[0] for k in (0,1)]
            x=rng.randrange(m); a=col[0][x]
            if col[0][(x+t)%m]!=a or col[1][x]==a or col[1][(x+s)%m]==a: continue
            def flip():
                for d,y in ((0,x),(0,(x+t)%m),(1,x),(1,(x+s)%m)): col[d][y]^=1
            flip(); new=sum(len(factor(m,s,t,col,k)) for k in (0,1))
            if new<=cur or rng.random()<.1: cur=new
            else: flip()
    raise SystemExit(f"no Hamilton decomposition found for m={m} s={s} t={t}")
def single(n,s):
    d=gcd(s,n); return [[(i+j*s)%n for j in range(n//d)] for i in range(d)]
def pair(n,s,t):
    d=gcd(gcd(s,t),n); m=n//d
    return [[(d*x+i)%n for x in c] for c in two_ham(m,s//d,t//d) for i in range(d)]
def decompose(n,S):
    S=sorted(S); k=len(S)
    if k%2==0: A=[S[i:i+2] for i in range(0,k,2)]; B=[S[:1]]+[S[i:i+2] for i in range(1,k-1,2)]+[S[-1:]]
    else: A=[S[:1]]+[S[i:i+2] for i in range(1,k,2)]; B=[S[i:i+2] for i in range(0,k-1,2)]+[S[-1:]]
    cost=lambda P:sum(gcd(p[0],n) if len(p)==1 else 2*gcd(gcd(*p),n) for p in P)
    assert cost(A)+cost(B)<=n-S[0],(n,S)
    P=min((A,B),key=cost); return [c for p in P for c in (single(n,*p) if len(p)==1 else pair(n,*p))]
def verify(n,S):
    D=decompose(n,S); assert len(D)<=(n-1)//2,(n,S,len(D))
    want={frozenset((x,(x+s)%n)) for x in range(n) for s in S}; got=[]
    for c in D:
        assert len(c)>=3 and len(set(c))==len(c)
        got+=[frozenset((c[i],c[(i+1)%len(c)])) for i in range(len(c))]
    assert len(got)==len(set(got)) and set(got)==want,(n,S)
if __name__=="__main__":
    a,b,c=map(int,sys.argv[1:]); N=0
    for n in range(3,a+1):
        R=range(1,(n+1)//2)
        for k in range(1,len(R)+1):
            for S in combinations(R,k): verify(n,S); N+=1
    print("all sets, n <=",a,":",N,"graphs ok",flush=True); P=0
    for m in range(5,b+1):
        for s,t in combinations(range(1,(m+1)//2),2):
            if gcd(gcd(s,t),m)==1:
                D=two_ham(m,s,t); assert all(sorted(h)==list(range(m)) for h in D); E2={frozenset((h[i],h[(i+1)%m])) for h in D for i in range(m)}
                assert E2=={frozenset((x,(x+g)%m)) for x in range(m) for g in (s,t)} and len(E2)==2*m; P+=1
    print("Hamilton pairs, m <=",b,":",P,"ok",flush=True)
    rng=random.Random(1); Q=0
    for n in range(a+1,c+1):
        for _ in range(12):
            q=rng.choice((.1,.3,.6,.9)); S=[s for s in range(1,(n+1)//2) if rng.random()<q or (gcd(s,n)>1 and rng.random()<.5)]
            if S: verify(n,S); Q+=1
    print("random sets, n <=",c,":",Q,"ok")
