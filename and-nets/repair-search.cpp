#include <chrono>
#include <iostream>
#include <set>
#include <utility>
#include "network.hpp"

Network lift(const Network& g,int source,int target,int other,bool negSource,bool negOther) {
    Network h=g;
    int a=h.n++;
    Mask j=1u<<source, b=1u<<other, bit=1u<<a;
    (negSource?h.m[a]:h.p[a])|=j;
    if(other!=source) (negOther?h.m[a]:h.p[a])|=b;
    bool negOld=bool(h.m[target]&j);
    h.p[target]&=~j;h.m[target]&=~j;
    ((negOld^negSource)?h.m[target]:h.p[target])|=bit;
    return h;
}

bool search(const Network& g,int maxN,std::chrono::steady_clock::time_point end,const std::string& output) {
    Scorer scorer(g);auto fixed=scorer.fixed_states();int bad=scorer.bad_cycles();
    if(fixed.empty()&&bad==0){write(g,output);std::cout<<"Solved dimension "<<g.n<<std::endl;return true;}
    if(g.n>=maxN||!fixed.empty()||bad==0)return false;
    std::set<std::pair<int,int>> edges;
    for(auto c:scorer.paths)for(unsigned k=0;k<c.size();++k)edges.insert({c[k],c[(k+1)%c.size()]});
    for(auto [j,i]:edges)for(int b=0;b<g.n;++b)for(int s=0;s<2;++s)for(int t=0;t<2;++t) {
        if(std::chrono::steady_clock::now()>=end)return false;
        if(j==b&&t)continue;
        auto h=lift(g,j,i,b,s,t);
        Scorer next(h);auto fixedNext=next.fixed_states();if(!fixedNext.empty())continue;
        int badNext=next.bad_cycles();
        if(!badNext){write(h,output);std::cout<<"Solved dimension "<<h.n<<" from "<<g.n<<"\n";return true;}
        if(h.n<maxN && badNext<=bad+1 && search(h,maxN,end,output))return true;
    }
    return false;
}
int main(int argc,char** argv) {
    if(argc!=5)return 2;
    Network g{};std::ifstream in(argv[1]);in>>g.n;
    for(int i=0;i<g.n;++i)in>>g.p[i]>>g.m[i];
    auto deadline=std::chrono::steady_clock::now()+std::chrono::seconds(std::stoi(argv[3]));
    bool found=search(g,std::stoi(argv[2]),deadline,argv[4]);
    if(!found)std::cout<<"No witness in this repair search"<<std::endl;
    return found?0:1;
}
