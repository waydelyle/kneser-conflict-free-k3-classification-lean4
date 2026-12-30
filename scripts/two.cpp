#include <vector>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using namespace std;
int main(int argc,char **argv){
 int n=atoi(argv[1]),k=atoi(argv[2]),r=atoi(argv[3]),h=argc>4?atoi(argv[4]):k;
 vector<unsigned> V,X;
 for(unsigned i=0;i<(1u<<n);++i){if(popcount(i)==k)V.push_back(i);if(popcount(i)==h)X.push_back(i);}
 int N=V.size(),top=2*N+X.size();
 auto id=[&](int m){return 1+2*int(lower_bound(V.begin(),V.end(),m)-V.begin());};
 vector<vector<int>> f{{1},{id((1<<r)-1+(((1<<(k-r))-1)<<k))}};
 vector<int> flag(1<<n);
 for(int i=0;i<N;++i){
 f.push_back({-2*i-1,-2*i-2});
 for(int j=0;j<i;++j){
 int d=popcount(V[i]&V[j]),u=V[i]|V[j];
 if(d<=r&&n-popcount(unsigned(u))<h)continue;
 if(d<=r&&!flag[u]){
 flag[u]=++top;++top;
 for(int l=0;l<X.size();++l)if(!(X[l]&u))for(int c=0;c<2;++c) f.push_back({-flag[u]-c,(2*c-1)*(2*N+1+l)});
 }
 for(int c=0;c<2;++c){
 vector<int> s{-2*i-1-c,-2*j-1-c};if(d<=r)s.push_back(flag[u]+c);f.push_back(std::move(s));
 }
 }}
 for(int l=0;l<X.size();++l)for(int c=0;c<2;++c){
 vector<int>s{(2*c-1)*(2*N+1+l)};
 for(int i=0;i<N;++i)if(!(X[l]&V[i]))s.push_back(2*i+1+c);
 f.push_back(std::move(s));}

 if(argc>5){
 int t=n>=12?3:2;
 for(unsigned a=0;a<(1u<<n);++a)if(popcount(a)==t)for(int c=0;c<2;++c){
 vector<int>s;
 for(int i=0;i<N;++i)if(!(a&V[i]))s.push_back(2*i+1+c);
 f.push_back(std::move(s));}
 // Lexicographic maximality under every transposition within each anchor cell.
 for(int z=0;z<n-1;++z)for(int w=z+1;w<n;++w){
 if((z<r)!=(w<r)||(z<k)!=(w<k)||(z<2*k-r)!=(w<2*k-r))continue;
 int last=0;
 for(int c:{1,0})for(int i=0;i<N;++i)if((V[i]>>z&1)&&!(V[i]>>w&1)){
 int x=2*i+1+c,y=id(V[i]^(1u<<z)^(1u<<w))+c;
 if(!last)f.push_back({x,-y});else f.push_back({-last,x,-y});
 int next=++top;
 if(!last){f.push_back({-x,-y,next});f.push_back({x,y,next});}
 else{f.push_back({-last,-x,-y,next});f.push_back({-last,x,y,next});}
 last=next;
 }}
 }
 printf("p cnf %d %zu\n",top,f.size());
 for(auto& s:f){for(int i:s)printf("%d ",i);puts("0");}
}
