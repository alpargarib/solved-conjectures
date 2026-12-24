"""Usage: python3 check_small_graphs.py N [part parts]   (needs geng from nauty)

Exact brute force over all connected graphs on N vertices, independent of the proof.
For each graph with a non-complete block: gcd over Q[t] of all coefficients (in x, resp. in y) of differences E_{<}-E_{<'}.
Claim holds for all complex t0 not in {0,1,-1} iff the gcd is c*t^a*(t-1)^b*(t+1)^d."""
import sys,subprocess,itertools,random,time
from fractions import Fraction as F
def g6(s):
    n=ord(s[0])-63; b=''.join(format(ord(c)-63,'06b') for c in s[1:]); N=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if b[k]=='1': N[i].add(j);N[j].add(i)
            k+=1
    return N
def allblocks_complete(N):
    # some block is not complete iff a-b-c, a!~c, and a,c are joined by a path avoiding b
    n=len(N)
    for b in range(n):
        for a in N[b]:
            for c in N[b]:
                if a<c and c not in N[a]:
                    S={a};st=[a]
                    while st:
                        for v in N[st.pop()]:
                            if v!=b and v not in S:S.add(v);st.append(v)
                    if c in S:return False
    return True
def trim(p):
    while p and p[-1]==0:p.pop()
    return p
def rem(a,b):
    a=a[:]
    while len(a)>=len(b):
        q=a[-1]/b[-1]; s=len(a)-len(b)
        for i,c in enumerate(b): a[i+s]-=q*c
        a.pop(); trim(a)
    return a
def gcd(a,b):
    while b: a,b=b,rem(a,b)
    return [c/a[-1] for c in a] if a else a
def strip(p):
    for r in (0,1,-1):
        while len(p)>1 and sum(c*r**i for i,c in enumerate(p))==0:
            q=[F(0)]*(len(p)-1); c=F(0)
            for i in range(len(p)-1,0,-1): c=p[i]+r*c; q[i-1]=c
            p=q
    return p
def perms(G):
    n=len(G); N=[sorted(G[v]|{v}) for v in range(n)]; out=[]
    def rec(v,used,s):
        if v==n: out.append(tuple(s)); return
        for u in N[v]:
            if not used>>u&1: s.append(u); rec(v+1,used|1<<u,s); s.pop()
    rec(0,0,[]); res=[]
    for s in out:
        seen=0;c=0
        for v in range(n):
            if not seen>>v&1:
                c+=1
                while not seen>>v&1: seen|=1<<v; v=s[v]
        res.append((s,c,sum(s[v]==v for v in range(n))))
    return res
def poly(P,rk,key):
    d={}
    for s,c,f in P:
        e=sum(rk[v]<rk[u] for v,u in enumerate(s)); k,w=key(c,f); r=d.setdefault(k,{}); r[e]=r.get(e,0)+w
    return d
def test(G,key,orders):
    P=perms(G); base=None; g=[]
    for rk in orders:
        d=poly(P,rk,key)
        if base is None: base=d; continue
        for k in d.keys()|base.keys():
            p=[F(0)]*(len(rk)+1)
            for e,w in d.get(k,{}).items():p[e]+=w
            for e,w in base.get(k,{}).items():p[e]-=w
            trim(p)
            if p: g=gcd(p,g) if g else [c/p[-1] for c in p]
        if g and len(strip(g))==1: return True
    return False if g else None   # None: order independent
if __name__=='__main__':
    n=int(sys.argv[1]);r,m=(sys.argv[2:4]+['0','1'])[:2] if len(sys.argv)>3 else ('0','1'); rnd=random.Random(7); t0=time.time()
    L=subprocess.run(['geng','-c','-q',str(n),f'{r}/{m}'],capture_output=True,text=True).stdout.split()
    keys={'x free,y=1':lambda c,f:(c,1),'y free,x=1':lambda c,f:(f,1),'y free,x=-1':lambda c,f:(f,(-1)**c),'y free,x=2/3':lambda c,f:(f,F(2,3)**c)}
    cnt=dict(block=0,other=0); bad=[]
    for s in L:
        G=g6(s); block=allblocks_complete(G)
        O=list(itertools.permutations(range(n)))
        if n>=6: rnd.shuffle(O); 
        if block: O=O[:150]
        cnt['block' if block else 'other']+=1
        for nm,key in keys.items():
            v=test(G,key,O)
            if v is not (None if block else True): bad.append((s,nm,v))
    print(n,r,cnt,'failures:',bad,round(time.time()-t0,1),'s',flush=True)
    sys.exit(bool(bad))
