#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <random>
#include <utility>
#include <vector>
#include "network.hpp"

using Edges=std::uint64_t;
using Pair=std::pair<Edges,Edges>; // chord, cycle edge

std::vector<std::vector<int>> odd_cycles(int n) {
    std::vector<std::vector<int>> result;
    for(int start=0;start<n;++start) {
        std::vector<int> path{start};
        auto dfs=[&](auto&& self)->void {
            if(path.size()>=3 && path.size()%2==1)result.push_back(path);
            for(int v=start+1;v<n;++v) if(std::find(path.begin(),path.end(),v)==path.end()){
                path.push_back(v);self(self);path.pop_back();
            }
        };
        dfs(dfs);
    }
    return result;
}

struct CandidateCycle {Edges edges; std::vector<Pair> options;};

int sources(Edges e,int n) { int count=0; for(int i=0;i<n;++i)if(e & (((1ull<<n)-1)<<(i*n)))++count;return count;}

int cost(Edges a,Edges b,int n,bool shared){return shared?sources(a,n)+sources(b,n):std::popcount(a)+std::popcount(b);}

bool find_sets(const std::vector<CandidateCycle>& all,Edges present,int budget,Edges& chords,Edges& cycleEdges,int n,bool shared) {
    int best=-1;
    std::vector<Pair> options;
    for(int i=0;i<int(all.size());++i) {
        if((present&all[i].edges)!=all[i].edges)continue;
        std::vector<Pair> current;
        bool covered=false;
        for(auto [a,b]:all[i].options) {
            if(!(present&a) || (cycleEdges&a) || (chords&b))continue;
            if((chords&a)&&(cycleEdges&b)){covered=true;break;}
            if(cost(chords|a,cycleEdges|b,n,shared)<=budget)current.emplace_back(a,b);
        }
        if(covered)continue;
        if(current.empty())return false;
        if(best==-1 || current.size()<options.size()){best=i;options=std::move(current);}
    }
    if(best==-1)return true;
    std::sort(options.begin(),options.end(),[&](const Pair& a,const Pair& b){
        return cost(chords|a.first,cycleEdges|a.second,n,shared)<cost(chords|b.first,cycleEdges|b.second,n,shared);
    });
    for(auto [a,b]:options){Edges ca=chords|a,cb=cycleEdges|b;if(find_sets(all,present,budget,ca,cb,n,shared)){chords=ca;cycleEdges=cb;return true;}}
    return false;
}

int main(int argc,char** argv){
    if(argc!=5 && argc!=6)return 2;
    bool shared=argc==6 && std::string(argv[5])=="shared";
    int n=std::stoi(argv[1]),limit=std::stoi(argv[2]),seconds=std::stoi(argv[3]);
    int budget=limit-n;
    if(n<3||n>8||budget<0||limit>12)return 2;
    auto end=std::chrono::steady_clock::now()+std::chrono::seconds(seconds);
    std::vector<CandidateCycle> all;
    auto bit=[&](int i,int j){return 1ull<<(i*n+j);};
    for(auto c:odd_cycles(n)){
        CandidateCycle item{0,{}};
        for(unsigned k=0;k<c.size();++k){
            int i=c[k],next=c[(k+1)%c.size()];
            Edges arc=bit(i,next);item.edges|=arc;
            for(int j:c)if(j!=i&&j!=next)item.options.emplace_back(bit(i,j),arc);
        }
        all.push_back(std::move(item));
    }
    std::vector<Edges> edgeList;for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(i!=j)edgeList.push_back(bit(i,j));
    std::mt19937_64 rng(171);
    std::uint64_t count=0,eligible=0;
    const std::uint64_t total=n<=5?(1ull<<edgeList.size()):~0ull;
    for(;count<total&&std::chrono::steady_clock::now()<end;++count){
        Edges graph=0;
        if(n<=5){for(unsigned i=0;i<edgeList.size();++i)if(count&(1ull<<i))graph|=edgeList[i];}
        else {unsigned density=20+rng()%61;for(auto e:edgeList)if(rng()%100<density)graph|=e;}
        Network g{n};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(graph&bit(i,j))g.m[j]|=1u<<i;
        if(!Scorer(g).fixed_states().empty())continue;
        ++eligible;
        Edges chords=0,arcs=0;
        if(!find_sets(all,graph,budget,chords,arcs,n,shared))continue;
        Network h=g;
        std::array<int,64> a{},b{};a.fill(-1);b.fill(-1);
        std::array<int,8> as{},bs{};as.fill(-1);bs.fill(-1);
        for(int e=0;e<n*n;++e)if(arcs&(1ull<<e)){
            int i=e/n,j=e%n,u=shared && as[i]>=0?as[i]:h.n++;
            as[i]=u;a[e]=u;h.p[u]|=1u<<i;h.m[j]&=~(1u<<i);h.m[j]|=1u<<u;
        }
        for(int e=0;e<n*n;++e)if(chords&(1ull<<e)){
            int i=e/n,j=e%n,u=shared && bs[i]>=0?bs[i]:h.n++;bs[i]=u;b[e]=u;h.p[u]|=1u<<i;h.m[j]|=1u<<u;
        }
        for(const auto& c:all)if((graph&c.edges)==c.edges){
            for(auto [ca,cb]:c.options)if((chords&ca)&&(arcs&cb)){
                h.p[a[std::countr_zero(cb)]]|=1u<<b[std::countr_zero(ca)];break;
            }
        }
        Scorer check(h);
        if(check.fixed_states().empty()&&check.bad_cycles()==0){write(h,argv[4]);std::cout<<"Witness dimension "<<h.n<<" from seed "<<n<<" after "<<count<<" graphs"<<std::endl;return 0;}
    }
    std::cout<<"No witness, seed dimension="<<n<<", graphs="<<count<<", fixed-point-free seeds="<<eligible<<std::endl;
    return 1;
}
