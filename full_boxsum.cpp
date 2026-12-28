#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using Big=__uint128_t;
string dec(Big x){return x<10?to_string((int)x):dec(x/10)+to_string((int)(x%10));}
int hi(int a){return a>>2;}
int pack(int a,int b){return 8*a+b;}
int hor(int i){return 2*(i>>5)+(i>>2&1);}
int hor4(int w){return 4*hor(w>>6)+hor(w&63);}
int xy(int i){return i>>3;}
int yy(int i){return i&7;}
int code(int i){return 4*(i>>3&3)+(i&3);}
bool valid(int i){return xy(i)&&yy(i);}
bool stdF[8][8][8][8][8],extraF[8][8][8][8][8];
vector<int> pairs0[8][8];
void faces(){
 // Sort vertices of a projected square; lift to two levels by a constant
 // or one of its two coordinates. Labels have bits H, forward, reverse.
 for(int x=1;x<8;x++)for(int y=1;y<8;y++)for(int a=1;a<8;a++)for(int z=1;z<8;z++)for(int t=1;t<8;t++){
  for(int alt:{0,1}){
   int labels[]={alt?a:x,alt?x:a,z,t,alt?y:a,alt?a:y};
   bool ok=true;
   for(int s:{0,15,10,5,12,3}){
    int seen=0,k=0;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
     int u=s>>i&1,v=s>>j&1;int bit=u==v?2:1-u;
     seen|=1<<(labels[k++]>>bit&1);
    }
    if(seen!=3)ok=false;
   }
   (alt?extraF:stdF)[x][y][a][z][t]=ok;
  }
  if(x==y&&stdF[x][y][a][z][t])pairs0[x][a].push_back(pack(z,t));
 }
}
struct Shape{int w;vector<int> g,h,k;};
vector<Shape> shape(int x,int y,int z){
 vector<Shape> out;
 for(int m=1;m<8;m++)for(int n=1;n<8;n++)for(int r=1;r<8;r++)for(int s=1;s<8;s++){
  Shape u;u.w=512*m+64*n+8*r+s;
  for(int t:pairs0[x][y])if(stdF[xy(t)][xy(t)][z][m][n]&&stdF[yy(t)][yy(t)][z][r][s])u.g.push_back(t);
  if(u.g.empty())continue;
  for(int t:pairs0[y][z])if(extraF[xy(t)][xy(t)][x][m][r]&&extraF[yy(t)][yy(t)][x][s][n])u.h.push_back(t);
  if(u.h.empty())continue;
  for(int t:pairs0[x][z])for(int v:pairs0[x][z])if(extraF[xy(t)][xy(v)][y][m][s]&&extraF[yy(t)][yy(v)][y][r][n])u.k.push_back(64*t+v);
  if(!u.k.empty())out.push_back(move(u));
 }
 return out;
}


U total[8][4096],ex[8][64][1024],pc[8][8][8];
U extmax[8],mx[8],f0[8];
int main(){ ofstream exportfile("boxsum.bin",ios::binary);
 faces();
 for(int y=1;y<=7;y++)for(int z=1;z<=7;z++){
  memset(ex,0,sizeof ex);
  for(int x=1;x<=7;x++){
   int p=4*hi(x)+2*hi(y)+hi(z);
   auto box=shape(x,y,z);
   vector<int> blocks[4096];
   for(int j=0;j<box.size();j++)for(int g:box[j].g)for(int h:box[j].h)blocks[64*g+h].push_back(j);
   for(int gh=0;gh<4096;gh++)if(blocks[gh].size()){
     static uint16_t counts[65536];static int touched[65536];int t=0;
     for(int j:blocks[gh]){
      int m=hor4(box[j].w)*4096;
      for(int k:box[j].k)if(!counts[m+k]++)touched[t++]=m+k;
     }
     U cost[256]={}; uint16_t cnt[256]={};
     for(int j=0;j<t;j++){
       int i=touched[j],l=16*(i>>12)+hor4(i%4096),ah=hor(gh>>6)*256+l;
       U f=counts[i];counts[i]=0; f0[p]=max(f0[p],f);
       pc[x][y][z]=max(pc[x][y][z],cost[l]+=f*f*f);
       total[p][1024*hor(gh%64)+ah]+=f; cnt[l]+=f;
       extmax[p]=max(extmax[p],ex[p][gh%64][ah]+=f);
    }
    if(t){uint32_t header[2]={unsigned((x*64+y*8+z)*4096+gh),uint32_t(*max_element(cost,cost+256))};exportfile.write((char*)header,8);exportfile.write((char*)cnt,512);}
   }
  }
 }
 for(int x=1;x<=7;x++)for(int y=1;y<=7;y++)for(int z=1;z<=7;z++){
   int p=4*hi(x)+2*hi(y)+hi(z);
   mx[p]=max(mx[p],pc[x][y][z]);
 }
 for(int p=0;p<8;p++)cout<<p<<" "<<*max_element(total[p],total[p]+4096)<<" "<<extmax[p]<<" "<<mx[p]<<" "<<f0[p]<<"\n";
 ofstream out("box_anchors.tsv");
 for(int x=1;x<=7;x++)for(int y=1;y<=7;y++)for(int z=1;z<=7;z++)out<<x<<" "<<y<<" "<<z<<" "<<pc[x][y][z]<<"\n";
}
