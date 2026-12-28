const fs=require('fs'),A=require('assert/strict')
const key=a=>[...new Set(a)].sort((a,b)=>a-b).join(' ')
for(let tag of process.argv.slice(2)){
 let [,type,cc,pp,rr]=tag.match(/^(ob|tip|mg|du|v-?\d|s[012])00111e(2|8)p(.)r(.)$/)
 let code=+cc,p=+pp,r=+rr

 const ls=fs.readFileSync(tag+'.cnf','utf8').trim().split(/\r?\n/)
 A.equal(ls.shift(),'p cnf 1095 '+ls.length)
 const got=new Set(ls.map(l=>key(l.split(' ').slice(0,-1).map(Number))))
 const ids=new Map(),want=new Set()
 function e(x,y){
  let u=x%4,v=y%4,i=x>>2,j=y>>2,dx=(u>>1)!=(v>>1),dz=(u%2)!=(v%2)
  let z=dz?[u%2,v%2]:[0,0],a=dx?[u>>1,v>>1]:[0,0]
  if(dz&&!dx&&![0,code].includes(i^j))a=[u>>1,v>>1]
  let mask=0
  for(let s=1;s<=16;s*=2)for(let t=s;t<=16;t*=2)if(((i^j)&s)&&((i^j)&t))mask|=2*t-s
  if(!dx&&!dz&&(i&4)===(j&4))mask&=~4
  let l=4*(i&mask)+2*a[0]+z[0],h=4*(j&mask)+2*a[1]+z[1]
  let k=Math.min(l,h)*128+Math.max(l,h)
  if(!ids.has(k))ids.set(k,ids.size+1)
  return ids.get(k)
 }
 const add=a=>want.add(key(a))
 add([-e(0,1)]);add([(r?1:-1)*e(0,2)])
 for(let a of [0,8])add([(p?1:-1)*e(a,40-a)])
 for(let j=0;j<5;j++)add([(j<2?-1:1)*e(0,4<<j)])
 // Number by traversal, then check geometry using integer midpoints.
 for(let s=1;s<128;s++)for(let t=1;t<s;t++)if(!(s&t)&&((s|t)&68)!==68)
 for(let a=0;a<128;a++)if(a<(a^s)&&a<(a^t)){
 let v=[a,a^s,a^t,a^s^t];for(let x of v)for(let y of v)if(x<y)e(x,y)}
 let mid=new Map,n=0
 for(let i=0;i<128;i++)for(let j=i+1;j<128;j++)if(((i^j)&68)!==68){
 let k=128*(i&j)+(i|j);if(!mid.has(k))mid.set(k,[]);mid.get(k).push([i,j])}
 for(let g of mid.values())for(let [a,b] of g)for(let [c,d] of g)if(a<c){
 let m=[e(a,b),e(c,d),e(a,c),e(a,d),e(b,c),e(b,d)]
 add(m);add(m.map(x=>-x));n++}
 A.equal(ids.size,1095);A.equal(n,16384)
 let z=code===2?32:8
 for(let pair=0;pair<4;pair++)add([0,2].flatMap(t=>[e(t,t+z+1)*(pair%2?-1:1),e(t+1,t+z)*(pair>=2?-1:1)]))
 if(type==='tip'){add([e(0,9)]);add([e(1,8)])}
 if(type==='mg')for(let i=0;i<2;i++)for(let sign of [-1,1])add([sign*e(i,33-i),sign*e(2+i,35-i)])
 if(type==='du'||type==='v-1'){for(let t of [-e(0,9),e(1,8),-e(0,33),-e(1,32),e(2,35),e(3,34)])add([t])}
 if(type.startsWith('s')||['v0','v1'].includes(type)){
  add([-e(0,9)]);add([e(1,8)])
  let pattern={s0:'00',s1:'11',s2:'0110'}[type.replace('v','s')]
  for(let [i,v] of [...pattern].entries())add([(v==='0'?-1:1)*e(i,i^33)])
  if(type==='s1'||type==='v1')add([e(2,35),e(3,34)])
 }
 if(!['s0','s1','du'].includes(type))add([-e(0,3),e(1,2)])
 for(let j=4;j<=64;j*=2){
 let pairs=[[0,1],[2,3],[0,2],[0,3],[1,2]].map(([a,b])=>[e(a,j+b),e(b,j+a)])
 let seen=new Set()
 function lex(i,pr){
 if(i===pairs.length)return
 let [x,y]=pairs[i];if(pairs.slice(0,i).some(w=>w[0]===x)){lex(i+1,pr);return}
 add([...pr,-x,y]);for(let t of [1,-1])lex(i+1,[...pr,x*t,y*t])}
 lex(0,[])}
 A.deepEqual(want,got)
 A(fs.readFileSync(tag+'.check','utf8').includes('s VERIFIED'))
 console.log(tag,n,ids.size,got.size,'PASS')
}

