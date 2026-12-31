// Node.js. Regenerate allowed clauses from the geometry, then check the certificate separately with lrat-trim.
const fs=require('node:fs'), assert=require('node:assert/strict')
const ids=new Map()
function edge(x,y){
 const d=x^y,low=d&-d
 let a=0,b=0
 for(let i=low;i<=d;i*=2){a|=x&i;b|=y&i}
 const name=32*Math.min(a,b)+Math.max(a,b)
 if(!ids.has(name))ids.set(name,ids.size+1)
 return ids.get(name)
}
const key=v=>[...new Set(v)].sort((x,y)=>x-y).join(' ')
const ok=new Set(), signed=new Set()
ok.add(key([-edge(0,1)]));ok.add(key([edge(0,2)]));ok.add(key([edge(0,16)]))
// Reconstruct variable numbering.
for(let s=1;s<32;s++)for(let t=1;t<s;t++)if(!(s&t))
 for(let x=0;x<32;x++)if(x<(x^s)&&x<(x^t)){
  let y=x^t,z=x^s,w=y^s
  for(let [i,j] of [[x,y],[x,z],[x,w],[y,z],[y,w],[z,w]])edge(i,j)
 }
assert.equal(ids.size,229)
// Independently use equality of coordinatewise sums for all rectangles.
let diag={}
for(let x=0;x<32;x++)for(let y=x+1;y<32;y++)(diag[[x&y,x|y]]??=[]).push([x,y])
for(let group of Object.values(diag))for(let [a,b] of group)for(let [c,d] of group)if(a<c){
 let r=[edge(a,b),edge(c,d),edge(a,c),edge(a,d),edge(b,c),edge(b,d)]
 ok.add(key(r));ok.add(key(r.map(x=>-x)))
}
for(let a=0;a<32;a++)for(let b=0;b<32;b++)for(let c=0;c<32;c++){
 let u=a^b,v=a^c
 if(!u||!v||u>=(v&-v)||(u!==1&&v!==16))continue
 for(let i of [1,-1])signed.add(key([edge(a,b),-edge(a,c),i*edge(a,b^c^a),i*edge(b,c)]))
}
const rows=fs.readFileSync('local.cnf','utf8').trim().split(/\r?\n/)
assert.equal(rows.shift(),'p cnf 229 1102')
assert.equal(rows.length,1102)
let used=new Set()
for(let row of rows){
 let v=row.trim().split(/\s+/).map(Number)
 assert.equal(v.pop(),0)
 let k=key(v)
 if(ok.has(k))continue
 assert(signed.has(k));used.add(k)
}
assert.equal(used.size,83)
assert.equal(ids.size,229)
console.log('Geometry and 83 signed candidates: PASS')

// Recover one witness per exclusion. Lower bits come first.
const reps=new Map()
for(let a=0;a<32;a++)for(let b=0;b<32;b++)for(let c=0;c<32;c++){
 let u=a^b,v=a^c
 if(!u||!v||u>=(v&-v)||(u!==1&&v!==16))continue
 for(let i of [1,-1]){
  let k=key([edge(a,b),-edge(a,c),i*edge(a,b^c^a),i*edge(b,c)])
  if(used.has(k)&&!reps.has(k))reps.set(k,[a,b,c,b^c^a])
 }
}
assert.equal(reps.size,83)
const opts=[[0,1],[0,2],[0,3],[1,2]]
const root=[...opts,...opts.map(([a,b])=>[b,a]),[0,0]]
const G=2n**52n
const H=JSON.parse(fs.readFileSync("budget.json","utf8").replace(/[0-9]+/g,'"$&"')).map(BigInt)
const stages=[1,2,4,56,60,112,114]
const data=stages.map(()=>new Map())
for (const [a,b,c,d] of reps.values()){
 const left=(a^b)===1
 for(const f of opts)for(const g of opts)for(const h of opts){
  function w(x){return [f[x&1],-1,g[x>>1&1]+4*(x>>2&3),-1,h[x>>4]]}
  let corners=[a,b,c,d].map(w)
  for(const u of corners)for(const v of corners)for(const [i,j] of root)for(const flip of [false,true]){
   const X=[i,...u],Y=[j,...v]
   if(flip)Y[left?2:4]=-2
   const end=left?[2,4,56,114,114,114]:[2,60,60,60,112,114]
   let l=X.findIndex((x,t)=>x!==Y[t]),r=X.findLastIndex((x,t)=>x!==Y[t])
   if(l<0)continue
   let stop=end[r], last=i===j?116:114
   if(stop>=last)continue
   if(X[l]>=0){
    let mask=-((X[l]^Y[l])&-(X[l]^Y[l]))
    X[l]&=mask;Y[l]&=mask
   }
   let s='',t='',n=1n
   for(let k=0;k<6;k++){
    if(k<l||end[k]>stop){s+='.';t+='.'}
    else if(X[k]<0){s+=X[k]===Y[k]?'g':'d';t+=s.at(-1);n*=X[k]===Y[k]?G:G*(G-1n)}
    else{s+=X[k].toString(16);t+=Y[k].toString(16)}
   }
   if(s===t)n/=2n
   const key=s<t?s+t:t+s
   for(let k=0;k<stages.length;k++)if(stages[k]>=stop&&stages[k]<last)data[k].set(key,n)
  }
 }
}
let e=3n,W=10n
for(let j=1;j<=115;j++){
 let map=data[stages.findLastIndex(i=>i<=j)]
 let h=1n
 for(let x of map.values())h+=x
 assert.equal(h,H[j-1],String(j))
 W+=1n+h+e;e=2n+h+2n*e
}
let V=1n
for(let j=1n;j<=280n;j++)V=V*(1408n-j)/j
assert.equal(W,7245394367067951431785485260862116283318330435043080n)
assert((2n*W+1000n)*V**2n<2n**2189n)
console.log("115 budgets, dimension PASS",W)
assert.deepEqual(fs.readFileSync('FinalBound.lean','utf8').match(/def projected : List Nat := (\[.*?\])/)[1].match(/[0-9]+/g).map(BigInt),H)
