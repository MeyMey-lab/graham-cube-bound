const fs=require("fs"),assert=require("assert/strict")
let data=fs.readFileSync("boxsum.bin")
assert(data.equals(fs.readFileSync("midpoint_sum.bin")))
const hs=i=>(i>>5)*2+(i>>2&1), key=(x,y,z)=>64*x+8*y+z
const any=new Uint32Array(512),left=new Uint32Array(32768),right=new Uint32Array(32768)
let first=new Map,last=new Map,central=[],seen=new Set()
function put(m,k,p){if(!m.has(k))m.set(k,[]);m.get(k).push(p)}
for(let j=0;j<data.length;j+=520){
 let idx=data.readUInt32LE(j),t=idx>>12,g=(idx>>6)&63,h=idx&63
 assert(!seen.has(idx));seen.add(idx)
 let x=t>>6,y=t>>3&7,z=t&7,word=4*(x>>2)+2*(y>>2)+(z>>2)
 let m=data.readUInt32LE(j+4),n=new Uint16Array(data.buffer,data.byteOffset+j+8,256)
 any[t]=Math.max(any[t],m)
 left[64*t+g]=Math.max(left[64*t+g],m)
 right[64*t+h]=Math.max(right[64*t+h],m)
 let p={x,y,z,g,h,n}
 if(word===1||word===6)put(first,t*64+h,p)
 if(word===0||word===7)put(last,t*64+g,p)
 if(word===3||word===4)central.push(p)
}
function ceilroot(x){
 let hi=1n,lo=0n
 while(hi**3n<x)hi*=2n
 while(hi-lo>1n){let m=(hi+lo)/2n;if(m**3n<x)lo=m;else hi=m}
 assert(hi**3n>=x);return hi
}
function wing(b,c,d,g,h,r,R){
 let costs=Array(1024).fill(0n)
 for(let a=1;a<=7;a++){
  if(a>>2!==(r^R))continue
  let candidates=R?last.get(key(c,d,a)*64+h):first.get(key(a,b,c)*64+g)
  if(!candidates)continue
  let x=R?b:a,z=R?a:d,inner=R?h:g
  let diag=BigInt(any[key(x,inner>>3,z)])*BigInt(any[key(x,inner&7,z)])
  for(let p of candidates){
   let l=R?g:p.g,u=R?p.h:h
   let a1=left[key(x,R?c:b,z)*64+l],a2=right[key(x,R?d:c,z)*64+u]
   let fee=ceilroot(diag*(BigInt(a1)*BigInt(a2))**2n)
   let off=hs(R?p.h:p.g)*256
   for(let j=0;j<256;j++)if(p.n[j])costs[off+j]+=fee*BigInt(p.n[j])
  }
 }
 return costs.reduce((a,b)=>a>b?a:b)
}
let totals=Array.from({length:2},()=>Array(4096).fill(0n))
for(let {x:b,y:c,z:d,g,h,n} of central){
 let r=b>>2
 let fee=wing(b,c,d,g,h,r,0)*wing(b,c,d,g,h,r,1)
 let ix=1024*hs(g)+256*hs(h)
 for(let i=0;i<256;i++)if(n[i])totals[r][ix+i]+=fee*BigInt(n[i])
}
let max=0n,where=0
for(let i=0;i<4096;i++){
 let v=totals[0][i]+totals[1][4095-i]
 if(v>max){max=v;where=i}
}
const bits=max.toString(2).length
let B=96+119*280+bits*39060,b=Math.ceil(200*(B+22)/83)
console.log({cases:seen.size,central:central.length,where,max,bits,B,b,top:2*(b+119)+13})
console.log(totals.map(t=>t.reduce((a,b)=>a>b?a:b)))
fs.writeFileSync("joint_counts.txt",totals.map(t=>t.join("\n")).join("\n")+"\n")
