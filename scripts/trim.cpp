#include <vector>
#include <string>
#include <iostream>
#include <cstdlib>
using namespace std;
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 vector<string> data;string line;int last=0;
 while(getline(cin,line)){
 if(line.empty()||line[0]<'0'||line[0]>'9')continue;
 char *p;int id=strtol(line.c_str(),&p,10);if(p[1]=='d')continue;
 if(id<=last)return 1;
 last=id;data.push_back(std::move(line));
 }
 if(data.empty()||data.back().find(" 0 ")!=data.back().find(' '))return 2;
 vector<bool> need(last+1);need[last]=true;
 for(auto it=data.rbegin();it!=data.rend();++it){
 char *p;int id=strtol(it->c_str(),&p,10);
 if(!need[id]){it->clear();continue;}
 while(strtol(p,&p,10)){}
 int j;while((j=strtol(p,&p,10))){if(j<0||j>=id)return 3;need[j]=true;}
 }
 for(auto& s:data)if(!s.empty())cout<<s<<'\n';
}
