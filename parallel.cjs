// Node.js 24. Reproduce the parallel-edge estimate using integers only.
// Compute the mask sum by differences, independently of Lean's overlap sum.
'use strict'
const E=n=>1n<<BigInt(n)
const H=52646479370912n,C=220584384300616n,M=273275466044589249334650706794690651498218327278311206n+H,P=5253118318314906563827813575338n
function choose(l,k){let v=1n,n=BigInt(l);for(let j=1n;j<=k;j++)v=v*(n+1n-j)/j;return v}
const m=11592n
// state z: empty prefix, v: nonempty, left-normalized, s: both ends.
// mode 0 counts both gaps fixed (the intersection of modes 1 and 2).
function budget(g){
 const blocks=[2,2,...Array(g).fill(-1),2,1,1,...Array(g).fill(-2),2,2]
 let W=10n,e=3n
 for(let j=1;j<12+2*g;j++){
  let count=0n
  for(let mode of [0,1,2])for(let left of [false,true]){
   let z=1n,s=0n,v=0n,i=j
   for(let k=0;k<blocks.length&&i>0;k++){
    let b=blocks[k],t=b===2&&i>=2?4n:2n,u=t===4n?8n:2n
    if((b<0&&mode!==-b)||(!k&&!left)||(k===blocks.length-1&&left))u=0n
    if(!k&&left) {s=u;v=u;z=0n}
    else {s+=u*(v+z);v=(t+u)*v+u*z}
    i-=b===2?2:1
   }
   count+=mode===0?-s:s
  }
  let h=count/2n
  W+=1n+h+e;e=2n+h+2n*e
 }
 return W
}
function vol(n,k){let z=0n;for(let j=0;j<=k;j++)z+=choose(n,j);return z}

const check=require('node:assert/strict')
const g=52,k=5,X=vol(g,k),N=E(g)
let F=0n,count=0n
// Fix a difference of weight i. Choose j ones of the first word on
// that support and h outside. The second word has i-j+h ones.
for(let i=0;i<=2*k;i++)for(let j=0;j<=i;j++){
 const h=k-Math.max(j,i-j)
 if(h<0)continue
 const pairs=choose(g,i)*choose(i,j)*vol(g-i,h)
 F+=E(i)*pairs
 count+=pairs
}
check.equal(X,2893164n)
check.equal(count,X**2n)
check.equal(F,5273810097681516n)
const z=351493978839n,D=E(96)
check(224n*X>248n*88n*m)
const left=(224n*X-248n*88n*m)**2n*N*D**2n
const right=v=>880000n*X*(D+176n*N*v)*(m*F*D+v*N*X*X)
check(right(z)<left && left<=right(z+1n))
const a=36n*z,d=2n*4n**5n*D
const n=1506,q=269,b=15,c=21
const V=choose(n,q),J=choose(n,q-b),U=choose(n,q-c)
const R=choose(n-q+b,b),T=choose(n-q+c,c),A=choose(n,b),B=choose(n,c)
let K=0n
for(let bit=E(256);bit;bit/=2n)if((K+bit)**4n<=J)K+=bit
check(K**4n<=J && J<(K+1n)**4n)
check.equal(K,63623858878856622996469400466188750293503286462569826982733525142493999076n)
check.equal(J*R,V*choose(q,b))
check.equal(U*T,V*choose(q,c))
const extra=(B*P)**3n
const x=d*(T*U*J*(3n*K*H+A*M)+J*R*K*C*(2n*U+extra))
const y=K*J*R*U*T*a
check(x<y)
const W=budget(g),cost=(2n*W+1000n)*V*V
check.equal(W,91341903664331647995612229806436655550381927132532173n)
check(E(2205)<=cost && cost<E(2206))
console.log({g,k,X,F,z,a,d,n,q,b,c,K,W})
console.log('strict charge, degree identities, strict incidence, dimension: PASS')
// Factor of improvement over the lower bound in LAYER.md.
const x0=29332216n,y0=E(42),u=x0-88n*m,v=m*88n**2n*(x0-1n)
const a0=36n*u*(y0*u-m*v), d0=m*v*v*(y0-1n)*2n*4n**5n*6n
console.log('floor(new guaranteed fraction / previous guaranteed fraction)',a*d0/(a0*d))
