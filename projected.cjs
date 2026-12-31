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
const lists=[new Set(),new Set(),new Set()]
for(let [a,b,c,d] of reps.values()){
 const side=(a^b)===1?1:2
 for(let l of opts)for(let m of opts)for(let r of opts){
  const emb=x=>4*l[x&1]+16*m[x>>1&1]+16*(x&12)+256*r[x>>4]
  const inner=[a,b,c,d].map(emb)
  for(let x of inner)for(let y of inner) {
   // Include either outer direction. Other common outer blocks normalized to 00.
   function add(t,u){
    lists[side].add(4096*t+u)
    lists[0].add(4096*t+u)
   }
   add(x,y)
   for(let [i,j] of opts)for(let s of [1,1024]){
    add(x+i*s,y+j*s);add(x+j*s,y+i*s)
   }
  }
 }
}
const g=52, E=x=>1n<<BigInt(x),k=12+2*g
let W=10n,e0=3n,trace=[]
for(let j=1;j<k;j++){
 const lengths=[0,Math.min(g,Math.max(j-4,0)),Math.min(g,Math.max(j-8-g,0))]
 const width=j-lengths[1]-lengths[2],cut=(1<<width)-1
 let h=0n
 for(let mode of [0,1,2]){
  const n=lengths[mode]; if(mode&&!n)continue
  const cache={},seen=new Set()
  for(let z of lists[mode]){
   const x=(z>>12)&cut,y=z&cut,d=x^y
   if(!d&&!mode)continue
   let lo=d?31-Math.clz32(d&-d):13,hi=d?31-Math.clz32(d):-1
   const split=mode===1?4:8, left=lo<split,right=hi>=split
   if(mode){lo=Math.min(lo,split);hi=Math.max(hi,split-1)}
   const mask=(2<<hi)-(1<<lo)
   const id=4096*(x&mask)+(y&mask)
   if(seen.has(id))continue
   seen.add(id)
   const inside=t=>lo<t&&t<=hi
   let free=0
   if(mode!==1&&inside(4))free+=lengths[1]
   if(mode!==2&&inside(8))free+=lengths[2]
   let ways=1n
   if(mode){
    // Sum over first and last differing bits of the active gap
    const state=+left+2*right; if(cache[state]) ways=cache[state];else {ways=0n
    for(let i=0;i<n;i++){
     let a=(left?i:0)
     ways+=E(1+a+(right?n-1-i:0))
     // sum over last bit l > i
     if(right)ways+=E(a+n-i)*(E(n-1-i)-1n)
     else ways+=E(a+2)*(E(2*(n-i-1))-1n)/3n
    } cache[state]=ways}
   }
   h+=ways*E(free)

  }

 }
 assert.equal(h%2n,0n)
 h=h/2n+1n // all horizontal-only tables together
 trace.push(String(h))
 W+=1n+h+e0;e0=2n+h+2n*e0
}
console.log(lists.map(s=>s.size),W,Math.log2(Number(W)))
fs.writeFileSync('projected-prefix.json',JSON.stringify(trace))
module.exports=W
