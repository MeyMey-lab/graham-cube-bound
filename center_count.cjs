const A=require('assert/strict')
let h=new Set(),p=new Set(),cross=new Set()
for(let a=0;a<32;a++)for(let b=0;b<a;b++){
 let d=a^b;if((d&17)===17)continue
 let mask=2**(32-Math.clz32(d))-(d&-d)
 h.add(32*(a&mask)+(b&mask))
 if(!(d&4))mask&=~4
 ;(d&4?cross:p).add(32*(a&mask)+(b&mask))
}
A.deepEqual([h.size,p.size,cross.size],[101,26,57])
console.log('before',h.size,'common',p.size,'change',cross.size,'width',p.size-4-1+2*(cross.size-1))
