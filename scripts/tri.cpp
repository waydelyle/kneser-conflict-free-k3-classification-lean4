#include <vector>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <map>
using namespace std;
int main(int argc,char **argv){
 int n=atoi(argv[1]),r=atoi(argv[2]),d=atoi(argv[3]); // minimum union outside A for a pair in B or C
 unsigned D=(1u<<(6-r))-1;
 vector<unsigned> V;
 for(unsigned i=0;i<(1u<<n);++i)if(popcount(i)==3)V.push_back(i);
 int N=V.size(),top=6*N;
 auto id=[&](unsigned m,int c){return 1+c+3*int(lower_bound(V.begin(),V.end(),m)-V.begin());};
 vector<vector<int>> f{{1},{id((1<<r)-1+(((1<<(3-r))-1)<<3),0)}};
 vector<int> flags(1<<n);
 for(int i=0;i<N;++i){
 for(int c=0;c<3;++c)for(int e=0;e<c;++e)f.push_back({-3*i-1-c,-3*i-1-e});
 for(int j=0;j<i;++j){
 int a=popcount(V[i]&V[j]);unsigned u=V[i]|V[j];
 if(a<=r&&!flags[u]){
 flags[u]=top+1;top+=3;
 for(int l=0;l<N;++l)if(!(V[l]&u))for(int c=0;c<3;++c) f.push_back({-flags[u]-c,-3*N-3*l-1-c});
 }
 for(int c=0;c<3;++c){
 vector<int> s{-3*i-1-c,-3*j-1-c};
 if(a<=r&&(!c||popcount(u&~D)>=d))s.push_back(flags[u]+c);
 f.push_back(std::move(s));
 }
 }}
 for(int l=0;l<N;++l){
 vector<int> choices;
 for(int c=0;c<3;++c){
 int b=3*N+3*l+1+c;choices.push_back(b);
 vector<int>s{-b};
 for(int i=0;i<N;++i)if(!(V[l]&V[i]))s.push_back(3*i+1+c);
 f.push_back(std::move(s));}
 f.push_back(choices);}
 if(d){
 vector<int> pairs;
 for(unsigned u=1;u<flags.size();++u)if(flags[u]&&popcount(u&~D)==d&&(u&~D)==(((1u<<d)-1)<<(6-r))){
 int v=flags[u]+1;pairs.push_back(v);
 vector<int> one{-v};
 for(int i=0;i<N;++i)if((V[i]&u)==V[i]){
 one.push_back(3*i+2);vector<int>s{-v,-3*i-2};
 for(int j=0;j<N;++j)if(j!=i&&(V[i]|V[j])==u)s.push_back(3*j+2);
 // Only one member needs a partner. Use a fresh oriented representative.
 int rep=++top;one.back()=rep;
 f.push_back({-rep,3*i+2});s[0]=-rep;s.erase(s.begin()+1);f.push_back(std::move(s));}
 f.push_back(one);
 }
 f.push_back(pairs);}
 // Lexicographic order under adjacent swaps preserving the fixed anchors
 for(int z=0;z<n-1;++z){
 if(z+1==r||z+1==3||z+1==6-r||z+1==6-r+d)continue;
 int last=0;
 for(int c:{1,2,0})for(int i=0;i<N;++i)if(((V[i]>>z)&3)==1){
 int x=3*i+1+c,y=id(V[i]^(3u<<z),c);
 if(!last)f.push_back({x,-y});else f.push_back({-last,x,-y});
 int next=++top;
 if(!last){f.push_back({-x,-y,next});f.push_back({x,y,next});}
 else{f.push_back({-last,-x,-y,next});f.push_back({-last,x,y,next});}
 last=next;
 }}
 printf("p cnf %d %zu\n",top,f.size());
 for(auto& s:f){for(int i:s)printf("%d ",i);puts("0");}
}
