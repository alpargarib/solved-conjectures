#!/usr/bin/env python3
"""Explicit graceful labelings of the rooted symmetric tree T(k1,k2,k3) with 0 at any prescribed vertex.
Vertices: () root, (i,) child, (i,j) grandchild, (i,j,l) leaf.  A vertex's parent is v[:-1]."""
import sys
def core(p,k,K,c,g,shift,lab,first):
    """p copies of H=T(k,K) (m=1+k(K+1) vertices).  g labels H by 0..m-1.  Copies are branches first..first+p-1.
    Even-depth vertices of copy i go to block i, the middle ones to block p-1-i; the blocks fill c+1..c+p*m."""
    m=1+k*(K+1)
    for i in range(p):
        for v,x in g.items():
            b=p-1-i if len(v)==1 else i
            lab[(first+i,)+v]=c+1+b*m+x
def H_end(k,K):            # root gets m-1 (its maximum); star blocks
    s=K+1; g={():k*s}
    for j in range(k):
        g[(j,)]=j*s
        for l in range(K): g[(j,l)]=(k-1-j)*s+1+l
    return g
def H_next(k):             # K=1: root gets m-2
    g={():2*k-1,(0,):0,(0,0):2*k}
    for j in range(k-1): g[(j+1,)]=2*k-1-(2*(k-1-j)); g[(j+1,0)]=2*k-1-(2*j+1)
    return g
def sigma(n,w):            # permutation of 0..2n-1 whose displacements are exactly +-1,...,+-n
    e=n//2; a=e if n%2 else e-1
    starts=[0,a,a+1,a+1+e,a+1+2*e]; L=[a,1,e,e,2*n-(a+1+2*e)]
    goal={}; pos=0
    for b in (2,0,4,1,3): goal[b]=pos; pos+=L[b]
    for b in range(5):
        if starts[b]<=w<starts[b]+L[b]: return goal[b]+L[b]-1-(w-starts[b])
def root_zero(k1,k,K):
    lab={}; m=1+k*(K+1); core(k1,k,K,0-0,H_end(k,K),0,lab,0)
    lab={v:x for v,x in lab.items()}; lab[()]=0
    return lab
def one_branch(k,K):       # k1=1: leaf (0,0,0)=0, vertex (0,0)=q
    q=1+k*(K+1); s=K+1; lab={():q-1,(0,):K,(0,0):q}
    for l in range(K): lab[(0,0,l)]=l
    for j in range(k-1):
        lab[(0,j+1)]=K+(k-1-j)*s
        for l in range(K): lab[(0,j+1,l)]=K+(j+1)*s-1-l
    return lab
def outer_main(k1,k,K):    # k1>=2: grandchild (0,0)=0; for K>=2 leaf (0,0,1)=q
    m=1+k*(K+1); q=k1*m; c=2*k; hi=lambda r:q-r; lab={():c,(0,):hi(K-1),(1,):hi(2*k*K+1)}
    for x in range(2*k):
        i,j=divmod(x,k); lab[(i,j)]=x
        for l in range(K):
            if x==0 and l>0: r=l-1
            elif x%2==0: r=K-1+(l>0)+l*(2*k-1)+k-x//2
            else: r=K-1+l*(2*k-1)+(4*k+1-x)//2
            lab[(i,j,l)]=hi(r)
    core(k1-2,k,K,c,H_end(k,K),0,lab,2); return lab
def outer_leaf(k1,k):      # k1>=2, K=1: leaf (0,0,0)=q
    m=1+2*k; q=k1*m; hi=lambda r:q-r; lab={():2*k-1,(0,):hi(1),(1,):hi(2*k)}
    for i in range(2):
        for j in range(k):
            x=i*k+j
            if x==2*k-1: x=2*k
            lab[(i,j)]=x
            r=0 if x==0 else 2*k+1 if x==2*k else sigma(k-1,2*k-2-x)+2
            lab[(i,j,0)]=hi(r)
    core(k1-2,k,1,2*k,H_next(k),0,lab,2); return lab
def labelings(k1,k,K):
    """one labeling with 0 at each level, as {level: labeling}"""
    q=k1*(1+k*(K+1)); comp=lambda f:{v:q-x for v,x in f.items()}
    r=root_zero(k1,k,K); out={0:r,1:comp(r)}
    if k1==1: f=one_branch(k,K); out[3]=f; out[2]=comp(f)
    else:
        f=outer_main(k1,k,K); out[2]=f; out[3]=comp(f) if K>=2 else comp(outer_leaf(k1,k))
    return out
def tree(k1,k,K): return [()]+[(i,) for i in range(k1)]+[(i,j) for i in range(k1) for j in range(k)]+[(i,j,l) for i in range(k1) for j in range(k) for l in range(K)]
def check(k1,k,K):
    V=tree(k1,k,K); q=len(V)-1
    for lev,f in labelings(k1,k,K).items():
        assert set(f)==set(V),(k1,k,K,lev,'vertices')
        assert sorted(f.values())==list(range(q+1)),(k1,k,K,lev,'labels')
        assert sorted(abs(f[v]-f[v[:-1]]) for v in V if v)==list(range(1,q+1)),(k1,k,K,lev,'edges')
        assert any(f[v]==0 and len(v)==lev for v in V),(k1,k,K,lev,'zero')
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 10; c=0
    for a in range(1,N+1):
        for b in range(1,N+1):
            for d in range(1,N+1): check(a,b,d); c+=1
    for a,b,d in ((2,40,3),(3,41,2),(2,57,1),(5,60,1),(7,1,30),(1,30,30)): check(a,b,d); c+=1
    print('all four levels OK for',c,'trees')
