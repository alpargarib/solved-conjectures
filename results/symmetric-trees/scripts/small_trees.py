#!/usr/bin/env python3
"""Rooted symmetric trees with five or more levels: search for a graceful labeling with 0 on every level
other than the first two (those are always possible).  First a backtracking search with a node limit
(exact.cpp), then simulated annealing for the cases it leaves open (anneal.cpp).
Usage: small_trees.py [max vertices] [seconds per case].  Needs a C++ compiler (c++)."""
import os, subprocess, sys, tempfile
def branchings(n):
    if n==1: yield (); return
    for k in range(1,n):
        if (n-1)%k==0:
            for s in branchings((n-1)//k): yield (k,)+s
def cases(n):
    for ks in branchings(n):
        if len(ks)<4 or all(k==1 for k in ks): continue      # four levels: theorem; paths: Rosa 1977
        par=[]; level=[0]; first=[0]; c=1
        for k in ks:
            new=[]
            for v in level:
                for _ in range(k): par.append(v); new.append(c); c+=1
            level=new; first.append(new[0])
        for d in range(2,len(first)): yield ks,d,' '.join(map(str,[n,*par,first[d]]))
N=int(sys.argv[1]) if len(sys.argv)>1 else 20; secs=sys.argv[2] if len(sys.argv)>2 else '3'
here=os.path.dirname(os.path.abspath(__file__))
with tempfile.TemporaryDirectory() as tmp:
    exe={}
    for name in ('exact','anneal'):
        exe[name]=os.path.join(tmp,name)
        subprocess.run(['c++','-O2','-std=c++17',os.path.join(here,name+'.cpp'),'-o',exe[name]],check=True)
    def run(name,arg,todo):
        out=subprocess.run([exe[name],arg],input=''.join(l+'\n' for *_,l in todo),capture_output=True,text=True,check=True).stdout.splitlines()
        assert len(out)==len(todo)
        for (_,_,line),o in zip(todo,out): assert o.split(' ',1)[1]==line
        return [t for t,o in zip(todo,out) if not o.startswith('YES')]
    total=0; bad=[]
    for n in range(5,N+1):
        C=list(cases(n)); todo=[]
        for ks,d,line in C:
            if ks[:3]==(1,1,1) and len(ks)==4 and d==2 and n%3!=1 and n%4!=1: total+=1; continue   # impossible: Theorem 2
            todo.append((ks,d,line))
        total+=len(todo)
        bad+=[t[:2] for t in run('anneal',secs,run('exact','3000000',todo))]
    print(total,'cases with at most',N,'vertices; not found although not excluded by Theorem 2:',bad or 'none')
