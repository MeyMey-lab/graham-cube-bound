const fs=require('node:fs'),path=require('node:path'),A=require('node:assert/strict')
const dir=path.resolve(process.argv[2]||'graham-2530')
const rd=f=>fs.readFileSync(path.join(dir,f),'utf8').trim()
process.chdir(path.join(dir,'three'))
const rows=require(path.join(dir,'three/types.cjs'))
const masses=new Map(rd('moment/mass.txt').split(/\r?\n/).map(x=>x.split(' ').map(BigInt)))
const lean=fs.readFileSync(path.join(__dirname,'FinalBound.lean'),'utf8')
const val=k=>BigInt(lean.split('def '+k+' := ')[1].split(/\s+/)[0])
const jobs=new Set(rd('three/queue.txt').split(/\r?\n/).filter(x=>x.includes('excluded')))
A.equal(jobs.size,6)
let h=0n,m=0n,c=0n,p=0n,a=[],b=[]
const terms=new Map(rd('three/otherterms.txt').split(/\r?\n/).map(x=>x.split(' ').map(BigInt)).map(([v,i])=>[Number(v),i]))
for(const [v,n,r,_,k] of rows){
 if(k===76){
  a.push(v)
  const y=masses.get(terms.get(v))**3n
  let z=1n;while(z*z<y)z*=2n
  for(let i=z/2n;i;i/=2n)if((z-i)**2n>=y)z-=i
  A((z-1n)**2n<y && y<=z*z)
  h+=n;m+=z
 }else{
  c+=n;p=p>r?p:r
  if(k===78){b.push(v);jobs.add('join_five_1078')}
  jobs.add('join_case_'+(1000+k));jobs.add('join_case_'+(2000+k))
 }
}
A.deepEqual(a,[61,203]);A.deepEqual(b,[45,57,75,139]);A.equal(rows.length,36)
A.equal(h,val('H'));A.equal(c,val('C'));A.equal(p,val('peak'));A.equal(m,val('M'))
A.equal(jobs.size,27)
const manifest=fs.readFileSync(path.join(__dirname,'two-types-inputs.txt'),'utf8').trim().split(/\r?\n/)
A.equal(manifest.length,jobs.size)
for(const line of manifest){
 const [sha,name]=line.split('  ')
 A(jobs.delete(name))
 A.equal(sha,require('node:crypto').createHash('sha256').update(fs.readFileSync(path.join(dir,'three',name+'.cnf'))).digest('hex'))
}
A.equal(jobs.size,0)
console.log('Frame split, norms, and 27 input hashes: PASS. LRAT replay is separate.')
