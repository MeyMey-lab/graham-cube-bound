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
