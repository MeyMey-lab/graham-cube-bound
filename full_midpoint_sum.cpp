#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using Pair=pair<int,int>;
using Clause=array<Pair,6>;
vector<Clause> checks[6];
int a[16];
int pairs[15]={1,2,4,3,12,6,24,5,14,27,36,7,34,16,25};
Pair label(int i,int j){
 int x=i/2,y=j/2;
 if(x==y)return {15,0};
 int d=x^y,mask=1;
 while(mask<=d)mask*=2;
 mask-=d&-d;
 int e=10*(x&mask)+(y&mask);
 int k=find(pairs,pairs+15,e)-pairs;
 assert(k<15);
 return {k,(i%2==j%2?2:1-i%2)};
}
void setup(){
 map<int,vector<Pair>>mid;
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)mid[16*(i&j)+(i^j)].push_back({i,j});
 int num=0;
 for(auto &[s,v]:mid)for(auto e:v)for(auto f:v)if(e<f){
   int p[4]={e.first,e.second,f.first,f.second};sort(p,p+4);
   Clause cl;int r=0,g=-1;bool usesM=false;
   for(int i:p)for(int j:p)if(i<j){
    auto l=label(i,j);cl[r++]=l;
    int k=l.first;
    if(k>=11&&k<15)usesM=true;
    if(k>=3&&k<11){
      int t=(k<5?0:k<7?1:2);
      assert(g==-1||g==t);g=t;
    }
   }
   num++;bool vertical=false;
   for(auto l:cl)if(l.first==15)vertical=true;
   if(vertical){
    set<Pair> terms(cl.begin(),cl.end());assert(terms.size()==4);
    for(auto l:terms)assert(l.first==15||l.first==terms.begin()->first);
   }else{assert(g>=0);checks[g+3*usesM].push_back(cl);}
 }
 assert(num==100);
}
bool valid(int g){
 for(auto &cl:checks[g]){
  int both=0;
  for(auto [v,b]:cl){both|=1<<(a[v]>>b&1);if(both==3)break;}
  if(both!=3)return false;
 }
 return true;
}
int hh[4096];
int load(int v,int p,int n){int h=0;while(n--){a[p+n]=v%8;h=2*h+v%8/4;v/=8;}return h;}
U base[8][4096],ex[8][64][1024],fmax0[8],pm[8],ext[8];
int main(){ ofstream exportfile("midpoint_sum.bin",ios::binary);
 setup();
 vector<int>words[3];
 for(int i=0;i<4096;i++)if((i&7)&&(i&56)&&(i&448)&&(i&3584)){
  hh[i]=load(i,7,4);words[2].push_back(i);
 }
 for(int i=0;i<64;i++)if((i&7)&&(i&56)){
   hh[i]=load(i,3,2);words[0].push_back(i);words[1].push_back(i);
 }
 for(int y=1;y<8;y++)for(int z=1;z<8;z++){
  memset(ex,0,sizeof ex);
  for(int x=1;x<8;x++){
   a[0]=x;a[1]=y;a[2]=z;int p=4*(x/4)+2*(y/4)+z/4;
   vector<int> allowed[3];
   for(int g=0;g<3;g++)for(int w:words[g]){
    load(w,3+2*g,g==2?4:2);
    if(valid(g))allowed[g].push_back(w);
   }
   vector<int> ids[64][64];vector<int> ks[4096];
   for(int m:words[2]){
    load(m,11,4);
    vector<int> ok[2];
    for(int g=0;g<2;g++)for(int v:allowed[g]){
     load(v,3+2*g,2);
     if(valid(g+3))ok[g].push_back(v);
    }
    if(ok[0].empty()||ok[1].empty())continue;
    for(int k:allowed[2]){
     load(k,7,4);if(valid(5))ks[m].push_back(k);
    }
    for(int l:ok[0])for(int r:ok[1])ids[l][r].push_back(m);
   }
   for(int l:allowed[0])for(int r:allowed[1]){
    static int counts[65536],keys[65536];int n=0;
    for(int m:ids[l][r])for(int k:ks[m]){int j=16*k+hh[m];if(!counts[j]++)keys[n++]=j;}
    U sums[256]={}; uint16_t cnt[256]={};
    for(int t=0;t<n;t++){
     int j=keys[t],b=16*hh[j/16]+j%16;
     U v=counts[j];counts[j]=0;
     fmax0[p]=max(fmax0[p],v);pm[p]=max(pm[p],sums[b]+=v*v*v);
     base[p][b+256*hh[l]+1024*hh[r]]+=v; cnt[((b>>4&1)*8+(b>>5&1)*4+(b>>6&1)*2+(b>>7&1))+16*((b&1)*8+(b>>1&1)*4+(b>>2&1)*2+(b>>3&1))]+=v;
     ext[p]=max(ext[p],ex[p][r][b+256*hh[l]]+=v);
    }
    if(n){uint32_t header[2]={unsigned((x*64+y*8+z)*4096+l*64+r),uint32_t(*max_element(sums,sums+256))};exportfile.write((char*)header,8);exportfile.write((char*)cnt,512);}
   }
  }
 }
 for(int p=0;p<8;p++)cout<<p<<" "<<*max_element(base[p],base[p]+4096)<<" "<<ext[p]<<" "<<pm[p]<<" "<<fmax0[p]<<"\n";
}
