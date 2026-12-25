# all block lists (r,s>=1 blocks, plus optional (x,0) and (0,y)) with A+B=v, |A|<=|B|, at least 3 blocks
import sys
def gen(a,b,mx):
    yield []
    for r in range(1,a+1):
        for s in range(1,b+1):
            if (r,s)<=mx:
                for t in gen(a-r,b-s,(r,s)): yield [(r,s)]+t
v=int(sys.argv[1]); amin=int(sys.argv[2])
for a in range(amin,v//2+1):
    b=v-a
    for t in gen(a,b,(a,b)):
        if len(t)<2: continue
        x=a-sum(r for r,_ in t); y=b-sum(s for _,s in t); t=t+([(x,0)] if x else [])+([(0,y)] if y else [])
        if len(t)>=3: print(len(t),*[z for p in t for z in p])
