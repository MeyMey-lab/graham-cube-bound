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
from math import comb,log2
G=2**52
for splice in (True,):
  events=[set() for _ in range(116)]
  for square in squares.values():
    side=1 if square[0]^square[1]==1 else 2
    endB,endC=(4,56) if side==1 else (60,112)
    for p,q,r in it.product(opt,repeat=3):
        words=[p[x%2]*4+q[x//2%2]*16+(x//4%4)*64+r[x//16]*256 for x in square]
        for a,b in it.product(words,repeat=2):
          for c,d in ((0,0),)+opt+tuple((y,x) for x,y in opt):
            x,y=a+c,b+d
            for change in [False,True]:
              diff=x^y
              if not diff and not change:continue
              L=4 if side==1 else 8
              end=114 if diff>>L else endC if change else endB if diff>>2 else 2
              if end==114 and splice and c!=d:continue
              cut={114:10,endC:L,endB:L,2:2}[end]
              low=min((diff&-diff).bit_length()-1 if diff else 16,L if change else 16)
              mask=(1<<cut)-(1<<low)
              z,w=sorted((x&mask,y&mask))
              gap1=2 if change and side==1 else int(low<4 and end>=56)
              gap2=2 if change and side==2 else int(low<8 and end>=112)
              for j in range(end,114 if splice and c!=d else 116):
                events[j].add((z,w,gap1,gap2))
  def size(z,w,a,b):
    f=lambda i:[1,G,G*(G-1)][i]
    return f(a)*f(b)//(2 if z==w else 1)
  H=[1+sum(size(*v) for v in S) for S in events[1:]]
  W=10+sum((h+2)*2**(114-i)-1 for i,h in enumerate(H))+3*(2**115-1)
  print(splice, W,log2((2*W+1000)*comb(1407,280)**2),[(i+1,round(h*2**(114-i)/W,3)) for i,h in enumerate(H) if h*2**(114-i)>W/100])
  assert H==json.loads(read('budget.json')) and (2*W+1000)*comb(1407,280)**2 < 2**2189
