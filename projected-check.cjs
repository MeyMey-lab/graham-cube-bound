// Node.js 24. Reproduce the parallel-edge estimate using integers only.
// Compute the mask sum by differences, independently of Lean's overlap sum.
'use strict'
const E=n=>1n<<BigInt(n)
const H=18561470109888n,C=254669393561640n,M=121520996284735603945406388018969275927795346124616226n+H,P=5869938599463350479633165680760n
function choose(l,k){let v=1n,n=BigInt(l);for(let j=1n;j<=k;j++)v=v*(n+1n-j)/j;return v}
const m=11592n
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
const z=439100593590n,D=E(96)
check(224n*X>248n*83n*m)
const left=(224n*X-248n*83n*m)**2n*N*D**2n
const right=v=>830000n*X*(D+166n*N*v)*(m*F*D+v*N*X*X)
check(right(z)<left && left<=right(z+1n))
const a=36n*z,d=2n*4n**5n*D
const n=1407,q=280,b=15,c=21
const V=choose(n,q),J=choose(n,q-b),U=choose(n,q-c)
const R=choose(n-q+b,b),T=choose(n-q+c,c),A=choose(n,b),B=choose(n,c)
let K=0n
for(let bit=E(256);bit;bit/=2n)if((K+bit)**4n<=J)K+=bit
check(K**4n<=J && J<(K+1n)**4n)

check.equal(J*R,V*choose(q,b))
check.equal(U*T,V*choose(q,c))
const extra=(B*P)**3n
const x=d*(T*U*J*(3n*K*H+A*M)+J*R*K*C*(2n*U+extra))
const y=K*J*R*U*T*a
check(x<y)
const W=require('./projected.cjs'),cost=(2n*W+1000n)*V*V
check.equal(W,50292220009406140409605134671390057185160022049656207n)
check(E(2191)<=cost && cost<E(2192) && V>E(232))
console.log({g,k,X,F,z,a,d,n,q,b,c,K,W})
console.log('strict charge, degree identities, strict incidence, dimension: PASS')
