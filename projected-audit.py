"""Independent check from the 83 retained exclusions and the vertex maps."""
import itertools as it, json, re, pathlib
from functools import cache
def read(x): return pathlib.Path(x).read_text(encoding="utf-8")
ids = {}
def edge(x,y):
    diff=x^y
    interval=((1<<diff.bit_length())-1) & -(diff&-diff)
    key=tuple(sorted((x&interval,y&interval)))
    return ids.setdefault(key,len(ids)+1)
for j in (1,2,16): edge(0,j)
for s in range(1,32):
    for t in range(1,s):
        if s&t: continue
        for x in range(32):
            if x<x^s and x<x^t:
                for i,j in it.combinations((x,x^t,x^s,x^s^t),2): edge(i,j)
assert len(ids)==229
selected=set()
for line in read('local.cnf').splitlines()[-83:]:
    i,j,k,l,end=map(int,line.split())
    assert i>0>j and k*l>0 and end==0
    selected.add((i,-j,abs(k),abs(l),k>0))
squares={}
for u in range(1,16):
    for v in range(2,32,2):
        if u>=v&-v or (u!=1 and v!=16): continue
        for x in range(32):
            y,z,w=x^u,x^v,x^u^v
            diag=sorted((edge(x,w),edge(y,z)))
            for sign in (True,False):
                q=(edge(x,y),edge(x,z),*diag,sign)
                if q in selected:
                    squares[q]=min(squares.get(q,(32,)),(x,y,z,w))
assert len(squares)==83
opt=((0,1),(0,2),(0,3),(1,2))
sets=[set(),set(),set()]
for square in squares.values():
    mode=1 if square[0]^square[1]==1 else 2
    for p,q,r in it.product(opt,repeat=3):
        words=[p[x%2]*4+q[x//2%2]*16+(x//4%4)*64+r[x//16]*256 for x in square]
        # One ordering per pair suffices. Use an outer zero block for common bits.
        for a,b in it.product(words,repeat=2):
            sets[mode].add(tuple(sorted((a,b))))
            for c,d in opt:
                for bit in (0,10):
                    sets[mode].add(tuple(sorted((a+(c<<bit),b+(d<<bit)))))
sets[0]=sets[1]|sets[2]
@cache
def profiles(width,mode):
    # Insert a sentinel change into a single gap, with one placeholder per gap.
    def expand(x): return x%16+((x&240)<<1)+((x>>8)<<10)
    reps=set()
    for a,b in sets[mode]:
        x=expand(a%(1<<width))
        y=expand(b%(1<<width))
        x,y=sorted((x,y))
        if mode: y|=1<<(5*mode-1)
        d=x^y
        if not d: continue
        m=((1<<d.bit_length())-1)&-(d&-d)
        reps.add(tuple(sorted((x&m,y&m))))
    types={}
    for x,y in reps:
        d=x^y
        lo=(d&-d).bit_length()-1
        hi=d.bit_length()-1
        t=(lo,hi,x==y-(1<<(5*mode-1)) if mode else False)
        types[t]=types.get(t,0)+1
    return types
@cache
def active(n,left,right):
    # Count by the span of the differences in the gap.
    if not n: return 0
    if left and right: return 4**n-2**n
    if left or right: return 2*(4**n-1)//3
    return 2*n+sum(4*(n-w+1)*4**(w-2) for w in range(2,n+1))
H=[]
for j in range(1,116):
    g=[0,min(max(j-4,0),52),min(max(j-60,0),52)]
    h=1
    for t in (0,1,2):
        if t and not g[t]:continue
        for (lo,hi,same),number in profiles(j-sum(g),t).items():
            v=number
            if t:
                v*=active(g[t],lo<5*t-1,hi>5*t-1)
                if same:
                    assert v%2==0
                    v//=2
            for a in (1,2):
                if a!=t and lo<5*a-1<hi: v*=2**g[a]
            h+=v
    H.append(h)
assert H==list(map(int,json.loads(read('projected-prefix.json'))))
assert H==json.loads(re.search(r'def projected : List Nat := (\[.*?\])',read('Projected.lean'))[1])
W=10+sum((h+2)*2**(114-i)-1 for i,h in enumerate(H))+3*(2**115-1)
assert W==50292220009406140409605134671390057185160022049656207
print('83 signed candidates, 115 prefix counts, Lean list and closed sum verified.')
