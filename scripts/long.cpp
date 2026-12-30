#include <vector>
#include <random>
#include <bit>
#include <cmath>
#include <iostream>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){
 int n=atoi(argv[1]),k=atoi(argv[2]),q=atoi(argv[3]),runs=atoi(argv[4]);
 mt19937 rnd(argc>5?atoi(argv[5]):42);
 vector<unsigned> v;
 for(unsigned i=0;i<(1u<<n);++i)if(popcount(i)==k)v.push_back(i);
 int N=v.size(),best=N;
 vector<vector<int>> adj(N);
 for(int i=0;i<N;++i)for(int j=0;j<N;++j)if(!(v[i]&v[j]))adj[i].push_back(j);
 for(int r=0;r<runs;++r){
 vector<int> col(N),cnt(N*(q+1)),s(N),used;
 int bad=N;
 auto change=[&](int i,int c,int d){
 for(int j:adj[i]){
 int& x=cnt[c*N+j];
 int z=(x+d==1)-(x==1);
 bad+=(s[j]+z==0)-(s[j]==0); s[j]+=z;x+=d;
 }
 col[i]=d==1?c:0;
 };
 double scale=pow(adj[0].size()/30.,.65);
 int steps=70000;
 for(int t=0;t<steps;++t){
 int a=-1,b=-1,c=1+rnd()%q,old=bad,h=0;
 if(!used.empty()&&rnd()%5){h=rnd()%used.size();a=used[h];c=col[a];change(a,c,-1);}
 if(a==-1||rnd()%5){b=rnd()%N;
 if(a>=0&&rnd()%2){unsigned u=v[a]^(1u<<(rnd()%n));u^=1u<<(rnd()%n);if(popcount(u)==k)b=lower_bound(v.begin(),v.end(),u)-v.begin();}
 if(col[b]){if(a>=0)change(a,c,1);continue;}
 change(b,c,1);}
 double T=(.18+1.05*pow(1.-double(t)/steps,2))*scale;
 if(bad<=old||rnd()*0x1p-32<exp((old-bad)/T)){
 if(a>=0){used[h]=used.back();used.pop_back();}if(b>=0)used.push_back(b);
 if(bad<best){best=bad;cerr<<r<<" "<<bad<<" "<<used.size()<<endl;}
 if(!bad){cout<<"sparse partial "<<n<<" "<<k<<" "<<q<<" 0\n";for(int i:used)cout<<v[i]<<" "<<col[i]<<"\n";return 0;}
 }else{if(b>=0)change(b,c,-1);if(a>=0)change(a,c,1);}
 }
 }
 return 1;
}
