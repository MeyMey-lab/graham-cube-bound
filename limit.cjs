// Reproduce LAYER.md with Node.js. All exclusion tests use integers.
// The optional logarithmic estimate only seeds a checked binary search.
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
function gap(g){let best=0n,D=1n,arg;for(let b=0;2*b<g;b++)for(let t=0;t<=1&&2*b+t<g;t++){
 let X=E(t)*vol(g-t,b),Y=E(g-2*b-t),u=X-88n*m,v=m*88n**2n*(X-1n),a=36n*u*(Y*u-m*v),d=m*v*v*(Y-1n)*2n*4n**5n*6n
 if(u<=0n||a<=0n)continue
 if(a*D>best*d){best=a;D=d;arg={g,b,t,X,Y,a,d}}
}return arg}

const check=require('node:assert/strict')
const cost=g=>2n*budget(g)+1000n
const target=2317
// The necessary inequality improves with n for fixed q,b.
// Find the largest n with choose(n,q)^2 <= max.
function maxN(q,max){
 const big=BigInt(q)
 let lo=big+500n,hi=big*E(Math.ceil(1072/q))+1n
 let ok=n=>choose(n,q)**2n<=max
 if(!ok(lo))return null
 if(q>=48){
  // For speed only. The exact bracket and the final point are checked.
  const l=max.toString(2).length-1
  const t=(l+Math.log2(Number(max*E(52)/E(l))/2**52))/2
  let x=Number(lo),y=Number(hi)
  while(y-x>1){
   let mid=Math.floor((x+y)/2),v=0
   for(let i=1;i<=q;i++)v+=Math.log2((mid+1-i)/i)
   if(v<=t)x=mid;else y=mid
  }
  if(ok(BigInt(x)))lo=BigInt(x)
  if(!ok(BigInt(y)))hi=BigInt(y)
 }
 check(!ok(hi))
 while(hi-lo>1n){
  let mid=(lo+hi)/2n
  if(ok(mid))lo=mid;else hi=mid
 }
 check(ok(lo)&&!ok(lo+1n))
 return lo
}
function limit(){
 const di=88n**4n*m**3n*2n*4n**5n*6n
 check((M*di)**4n>36n**4n*E(1009))
 check(3n*H*di>36n*E(121))
 for(let g=1;g<=50;g++)check(!gap(g))
 check(cost(51)>E(173))
 check((256n*947n**4n)**21n>E(63)*(27n*968n**4n)**21n)
 check(choose(520,20)<E(121))
 check(choose(1300,500)>E(1072))
 let tests=0,checked=[]
 for(let g=51;g<=100;g++){
  let w=cost(g)
  if(w*E(2018)>=E(target))continue
  let qg=gap(g);if(!qg)continue
  let {a,d}=qg
  if(w*(M*d)**8n>=E(target)*a**8n)continue
  checked.push(g)
  const max=(E(target)-1n)/w
  for(let q=1;q<800;q++){
   const big=BigInt(q)
   const n=maxN(q,max)
   if(n===null)continue
   for(let b=1;b<=Math.min(q,20);b++){
    let R=choose(n-big+BigInt(b),b)
    if(a*R<=3n*d*H)continue
    let J=choose(n,q-b),A=choose(n,b)
    tests++
    check(J*(a*R-3n*d*H)**4n<=(d*A*M)**4n,JSON.stringify([g,q,b,String(n)]))
   }
  }
 }
 console.log("Excluded through",target,"gap sizes surviving preliminary bounds",checked,"final comparisons",tests)
}
function witness(){
 const g=54,{a,d,b:radius,t,X,Y}=gap(g),n=1519,q=292,b=17,c=21
 let N=choose(n,q),J=choose(n,q-b),U=choose(n,q-c)
 let R=choose(n-q+b,b),T=choose(n-q+c,c),A=choose(n,b),B=choose(n,c)
 let K=406838944882454911205267505402783971507421129081692243252275124386954797121742n
 check.equal(radius,6);check.equal(t,0)
 check.equal(J*R,N*choose(q,b));check.equal(U*T,N*choose(q,c))
 let extra=(B*P)**3n
 check(K**4n<=J&&J<(K+1n)**4n)
 check(d*(T*U*J*(3n*K*H+A*M)+J*R*K*C*(2n*U+extra))<K*J*R*U*T*a)
 let W=budget(g)
 check(cost(g)*N*N<E(target+1))
 console.log({g,radius,t,X,Y,n,q,b,c,W,top:target+1})
}
witness()
limit()
