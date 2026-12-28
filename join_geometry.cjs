const assert=require("assert/strict")
const pair=(x,y)=>{
 let d=x^y,mask=2**(32-Math.clz32(d))-(d&-d)
 assert(x<y)
 return (x&mask)*32+(y&mask)
}
let reps=[[0,1],[0,2],[0,4],[0,3],[1,2],[0,6],[2,4],[0,5],[1,4],[2,7],[3,6],[0,7],[3,4],[1,6],[2,5]]
let index=new Map(reps.map(([x,y],i)=>[pair(x,y),i]))
function box(f){
 let a=reps.map(([i,j])=>pair(f(i),f(j)))
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)assert.equal(a[index.get(pair(i,j))],pair(f(i),f(j)))
 assert.equal(new Set(a).size,15)
 return a
}
let [A,B,C]=[0,1,2].map(t=>box(i=>i<<t))
let known=new Set([...A,...B,...C])
assert.equal(known.size,37)
let used=new Set(known)
for(let [U,V,t] of [[A,B,0],[B,C,1]]){
 assert.deepEqual(U.slice(5,7),V.slice(3,5))
 let shared=Array.from({length:4},()=>[])
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  let a=box(k=>((k&1)+2*(k&2?j:i)+2*(k&4))<<t)
  for(let x of a.slice(0,7))assert(known.has(x))
  assert.equal(a[0],U[0]);assert.equal(a[2],V[2])
  if((i^j)==1){assert.equal(a[1],U[1]);assert.deepEqual(a.slice(3,5),U.slice(3,5))}
  if((i^j)==2){assert.equal(a[1],V[1]);assert.deepEqual(a.slice(5,7),V.slice(5,7))}
  if((i^j)==3)assert.equal(a[1],U[5+i])
  shared[i].push(a.slice(7,9));shared[j].push(a.slice(9,11))
  for(let x of a.slice(11)){assert(!used.has(x));used.add(x)}
 }
 for(let l of shared){
  assert.equal(l.length,3);for(let w of l)assert.deepEqual(w,l[0])
  for(let x of l[0]){assert(!used.has(x));used.add(x)}
 }
}
let target=new Set()
for(let i=0;i<32;i++)for(let j=i+1;j<32;j++)if(((i^j)&17)!==17)target.add(pair(i,j))
assert.equal(target.size,101);assert.deepEqual(used,target)
console.log("PASS: 3 central boxes and 12 additional boxes. All 101 representatives and shared ordered labels agree.")
