// C++20. Emit DIMACS or solve directly using CaDiCaL.
#include <bit>
#include <cadical.hpp>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <stdexcept>
using namespace std;
int main(int argc,char** argv) {
 if(argc!=6) return 2;
 string mode=argv[1], action=argv[5];
 int n=stoi(argv[2]),k=stoi(argv[3]),q=stoi(argv[4]);
 if((mode!="full" && mode!="partial") || k<1 || n<2*k+1 || n>22 || q<1 || q>10) return 2;
 vector<unsigned> V;
 for(unsigned i=1;i<(1u<<n);i++) if(popcount(i)==k) V.push_back(i);
 const int N=V.size();
 auto x=[&](int v,int c){return v*q+c+1;};
 int top=N*q;
 vector<vector<int>> clauses;
 auto emit=[&](vector<int> s){clauses.push_back(std::move(s));};
 for(int i=0;i<N;i++){
   vector<int> row;
   for(int c=0;c<q;c++){
     row.push_back(x(i,c));
     for(int b=0;b<c;b++) emit({-x(i,c),-x(i,b)});
   }
   if(mode=="full") emit(row);
 }
 // Fix the unique color and its witness in N(last) by permuting colors and [n].
 emit({x(0,0)});
 for(int j=1;j<N;j++) if(!(V[j]&V.back())) emit({-x(j,0)});
 for(unsigned a:V){
   vector<int> some;
   for(int c=0;c<q;c++){
     int u=++top;
     some.push_back(u);
     vector<int> atleast{-u};
     for(int i=0;i<N;i++) if(!(a&V[i])) atleast.push_back(x(i,c));
     emit(atleast);
     // Unconditional prefix flag if any earlier variable is set.
     int prev=0;
     for(int i=1;i<(int)atleast.size();i++){
       int z=atleast[i];
       if(prev) emit({-u,-prev,-z});
       if(i+1<(int)atleast.size()){
         int next=++top;
         emit({-z,next});
         if(prev) emit({-prev,next});
         prev=next;
       }
     }
   }
   emit(some);
 }
 if(action=="cnf"){
   printf("p cnf %d %zu\n",top,clauses.size());
   for(auto&r:clauses){for(int z:r)printf("%d ",z); puts("0");}
   return 0;
 }
 CaDiCaL::Solver sat;
 sat.set("quiet",1);
 for(auto&r:clauses){for(int z:r)sat.add(z);sat.add(0);}
 sat.limit("conflicts",stoi(action));
 int result=sat.solve();
 if(result!=10){fprintf(stderr,"%s\n",result==20?"UNSAT":"UNKNOWN");return result==20?20:3;}
 printf("%s %d %d %d\n",mode.c_str(),n,k,q);
 for(int i=0;i<N;i++){
   int value=0;
   for(int c=0;c<q;c++) if(sat.val(x(i,c))>0)value=c+1;
   printf("%u %d\n",V[i],value);
 }
}
