const fs=require('fs'),assert=require('assert/strict')
const file=fs.readFileSync('midpoint_sum.bin')
const first=new Map(),last=new Map(),bound=new Map(),mids=[]
const paired=n=>[Math.floor(n/8),n%8]
const bit=n=>Number(n>=4)
const high=n=>2*bit(paired(n)[0])+bit(paired(n)[1])
const list=(map,key,o)=>{if(!map.has(key))map.set(key,[]);map.get(key).push(o)}
for(let j=0;j<file.length;j+=520){
 let code=file.readUInt32LE(j),h=code%64,g=Math.floor(code/64)%64
 let [z,y,x]=[4096,32768,262144].map(k=>Math.floor(code/k)%8)
 const val=file.readUInt32LE(j+4)
 const cells=[]
 for(let k=0;k<256;k++){const t=file.readUInt16LE(j+8+2*k);if(t)cells.push([k,BigInt(t)])}
 for(let [l,r] of [[0,0],[0,h],[g,0]]){
   let id=[x,y,z,l,r].join()
   bound.set(id,Math.max(bound.get(id)||0,val))
 }
 if(bit(y)===bit(z)&&bit(x)!==bit(y)){
  mids.push([x,y,z,g,h,cells])
 }
 if(bit(x)===bit(y)&&bit(x)!==bit(z))list(first,[y,z,h].join(),[x,g,cells])
 if(bit(x)===bit(y)&&bit(x)===bit(z))list(last,[x,y,g].join(),[z,h,cells])
}
function weight(l,u,v,r,i,j,k){
 let t=1n
 for(let [e,a,b] of [[u,i,0],[u,i,0],[v,0,k],[v,0,k],...paired(j).map(e=>[e,0,0])]){
  t*=BigInt(bound.get([l,e,r,a,b].join())||0)
 }
 let s=BigInt(Math.max(1,Math.ceil(Math.cbrt(Number(t)))))
 while(s**3n<t)s++
 while(s>1n&&(s-1n)**3n>=t)s--
 assert(s**3n>=t&&(s===1n||(s-1n)**3n<t))
 return s
}
function side(b,c,d,g,h,left){
 let costs=Array(1024).fill(0n)
 for(let [end,w,v] of (left?first.get([b,c,g].join()):last.get([c,d,h].join()))||[]){
  let fee=left?weight(end,b,c,d,w,g,h):weight(b,c,d,end,g,h,w)
  for(let [i,n] of v)costs[high(w)*256+i]+=fee*n
 }
 let m=0n;for(let v of costs)if(v>m)m=v
 return m
}
let sums=Array(8192).fill(0n)
for(let [b,c,d,g,h,v] of mids){
 let product=side(b,c,d,g,h,true)*side(b,c,d,g,h,false)
 for(let [j,n] of v)sums[bit(b)*4096+high(g)*1024+high(h)*256+j]+=product*n
}
const expected=fs.readFileSync("joint_counts.txt","utf8").trim().split(/\s+/).map(BigInt)
assert.deepEqual(sums,expected)
let m=0n
for(let i=0;i<4096;i++){let v=sums[i]+sums[8191-i];if(v>m)m=v}
console.log("All 8192 counts match. Joint bound",m.toString(),m.toString(2).length)
