#!/usr/bin/env python3
"""Independent check, sharing no code with construct.py: exhaustive search on small trees given only by
their branching numbers.  Confirms (1) every four-level tree tried has a graceful labeling with 0 at every
level, (2) for the brooms [1,1,1,m] exactly which vertices can get 0."""
import sys
from itertools import product
def tree(ks):
    par=[-1]; lev=[0]; cur=[0]
    for d,k in enumerate(ks):
        nxt=[]
        for v in cur:
            for _ in range(k): par.append(v); lev.append(d+1); nxt.append(len(par)-1)
        cur=nxt
    return par,lev
def can(ks,z):
    """is there a graceful labeling with 0 at vertex z?  Place edge lengths q,q-1,...,1 in turn."""
    par,_=tree(ks); n=len(par); q=n-1; adj=[[] for _ in par]
    for v in range(1,n): adj[v].append(par[v]); adj[par[v]].append(v)
    lab=[-1]*n; at=[-1]*n; lab[z]=0; at[0]=z
    def ok(v,x,need):          # label v by x: lengths to labeled neighbours must be new and <= need
        s=set()
        for w in adj[v]:
            if lab[w]>=0:
                e=abs(x-lab[w])
                if e>need or e in used or e in s: return None
                s.add(e)
        return s
    used=set()
    def rec(L):
        while L and L in used: L-=1
        if L==0: return True
        for x in range(q-L+1):
            y=x+L; a,b=at[x],at[y]
            if a>=0 and b>=0: continue
            if a<0 and b<0: cand=[(u,v) for u in range(n) if lab[u]<0 for v in adj[u] if lab[v]<0]
            elif a>=0: cand=[(a,v) for v in adj[a] if lab[v]<0]
            else: cand=[(u,b) for u in adj[b] if lab[u]<0]
            seen=set()
            for u,v in cand:
                new=[(w,t) for w,t in ((u,x),(v,y)) if lab[w]<0]
                key=tuple((par[w],t,len(adj[w])) if len(adj[w])==1 else (w,t) for w,t in new)
                if key in seen: continue     # equal leaves are interchangeable
                seen.add(key); done=[]; good=True
                for w,t in new:
                    s=ok(w,t,L)
                    if s is None: good=False; break
                    lab[w]=t; at[t]=w; used.update(s); done.append((w,t,s))
                if good and rec(L): return True
                for w,t,s in reversed(done): lab[w]=-1; at[t]=-1; used.difference_update(s)
        return False
    return rec(q)
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 13; M=int(sys.argv[2]) if len(sys.argv)>2 else 11
    c=0
    for ks in product(range(1,N),repeat=3):
        if 1+ks[0]*(1+ks[1]*(1+ks[2]))>N: continue
        _,lev=tree(ks)
        for d in range(4): assert can(ks,lev.index(d)),(ks,d)
        c+=1
    print('exhaustive search: zero possible on all levels for all',c,'four-level trees with at most',N,'vertices')
    for m in range(1,M+1):
        got=[can((1,1,1,m),z) for z in range(5)]; q=m+3
        assert got==[True,True,q%3==0 or q%4==0,True,True],(m,got)
    print('exhaustive search: brooms [1,1,1,m] agree with the 3-or-4 rule for m <=',M)
