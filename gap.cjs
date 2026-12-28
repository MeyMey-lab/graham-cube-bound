const fs=require('fs'),assert=require('assert/strict')
function check(name,bits,expected){
 let n=1<<bits,lines=fs.readFileSync(name+'.cnf','utf8').trim().split(/\r?\n/),header=lines.shift()
 let vars=new Map(),known=new Set(),table=new Map(),extras=new Set()
 function edge(i,j){let v=0,u=0
 for(let t=1;t<n;t*=2)if(((i^j)&(2*t-1))&&((i^j)>=t)&&(bits===5||t!==8||((i^j)&8))){v+=j&t;u+=i&t}
 let k=Math.min(v,u)+n*Math.max(v,u)
 if(!vars.has(k))vars.set(k,vars.size+1)
 return vars.get(k)}
 function key(a){return [...new Set(a)].sort((a,b)=>a-b).join(' ')}
 function ok(a){known.add(key(a))}
 if(bits===5){for(let i=1;i<n;i*=2)ok([i===1?-edge(0,i):edge(0,i)])}
 else{ok([-edge(0,1)]);ok([edge(0,32)])}
 // Match variable numbers by first occurrence, then regenerate constraints by midpoint.
 for(let u=1;u<n;u++)for(let v=1;v<u;v++)if(!(u&v))for(let a=0;a<n;a++)if(a<(a^u)&&a<(a^v)){
 let l=[a,a^u,a^v,a^u^v];for(let i of l)for(let j of l)if(i<j)edge(i,j)}
 assert.equal(vars.size,expected);assert.equal(header,"p cnf "+expected+" "+lines.length)
 let mid={}
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)(mid[[i&j,i|j]]??=[]).push([i,j])
 for(let group of Object.values(mid))for(let [a,b] of group)for(let [c,e] of group)if(a<c){
 let row=[edge(a,b),edge(c,e),edge(a,c),edge(a,e),edge(b,c),edge(b,e)]
 ok(row);ok(row.map(x=>-x))}
 if(bits===5){
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b)for(let c=0;c<n;c++)if(a!==c&&Math.floor(Math.log2(a^b))<Math.log2((a^c)&-(a^c))){
 let e=a^b^c
 for(let sign of [-1,1])extras.add(key([edge(a,b),-edge(a,c),sign*edge(a,e),sign*edge(b,c)]))}
 }
 let count=0
 for(let line of lines){
 let l=line.split(' ').map(Number);assert.equal(l.pop(),0);let k=key(l)
 if(!known.has(k)){assert(extras.has(k));count++}
 }
 assert.equal(count,99)
 console.log('Verified 99 signed candidates')
}
check("gap_min",5,229)
