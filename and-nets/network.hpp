#pragma once
#include <array>
#include <bit>
#include <fstream>
#include <random>
#include <string>
#include <vector>

using Mask = unsigned;
struct Network {
    int n;
    std::array<Mask, 12> p{}, m{};
};

Network ruet() {
    Network g{12};
    for (int i=0; i<4; ++i) {
        const int a=4+2*i, b=a+1;
        g.p[a]=(1u<<i)|(1u<<b);
        g.p[b]=1u<<i;
        g.m[(i+1)%4]|=1u<<a;
        g.m[(i+2)%4]|=(1u<<i)|(1u<<b);
    }
    return g;
}

Network merge(const Network& g, int remove, int keep, std::mt19937& rng) {
    Network h{g.n-1};
    auto remap=[&](int v) { if(v==remove) v=keep; return v-(v>remove); };
    for(int i=0;i<g.n;++i) if(i!=remove) {
        int a=remap(i);
        for(int j=0;j<g.n;++j) {
            int b=remap(j);
            if(a==b) continue;
            Mask bit=1u<<b;
            if(g.p[i]&(1u<<j)) {
                if(!(h.m[a]&bit) || rng()%2) { h.m[a]&=~bit; h.p[a]|=bit; }
            }
            if(g.m[i]&(1u<<j)) {
                if(!(h.p[a]&bit) || rng()%2) { h.p[a]&=~bit; h.m[a]|=bit; }
            }
        }
    }
    return h;
}

void write(const Network& g,const std::string& path) {
    std::ofstream f(path);
    f<<"{\n  \"dimension\": "<<g.n<<",\n  \"rows\": [\n";
    for(int i=0;i<g.n;++i) {
        f<<"    {\"positive\": [";
        bool first=true;
        for(int j=0;j<g.n;++j) if(g.p[i]&(1u<<j)){if(!first)f<<", ";f<<j;first=false;}
        f<<"], \"negative\": [";first=true;
        for(int j=0;j<g.n;++j) if(g.m[i]&(1u<<j)){if(!first)f<<", ";f<<j;first=false;}
        f<<"]}"<<(i+1<g.n?",":"")<<"\n";
    }
    f<<"  ]\n}\n";
}

struct Scorer {
    const Network& g;
    std::array<Mask,12> outgoing{};
    int cycles=0;
    int localized=0;
    std::vector<std::vector<int>> paths;
    std::vector<int> path;
    explicit Scorer(const Network& network):g(network) {
        for(int i=0;i<g.n;++i) {
            Mask bits=g.p[i]|g.m[i];
            while(bits) { int j=std::countr_zero(bits); bits&=bits-1; outgoing[j]|=1u<<i; }
        }
    }
    void visit(int start,int u,Mask seen,Mask must1,Mask must0,bool odd) {
        // The target row must satisfy all literals except the edge source.
        Mask next=outgoing[u]&(~((1u<<start)-1));
        while(next) {
            int v=std::countr_zero(next); next&=next-1;
            if(v!=start && (seen&(1u<<v))) continue;
            Mask p=must1|(g.p[v]&~(1u<<u));
            Mask m=must0|(g.m[v]&~(1u<<u));
            if(p&m) continue;
            bool sign=odd^bool(g.m[v]&(1u<<u));
            if(v==start) { if(sign) {++cycles; localized += 1 << (g.n-std::popcount(p|m)); paths.push_back(path);} }
            else {path.push_back(v); visit(start,v,seen|(1u<<v),p,m,sign); path.pop_back();}
        }
    }
    int bad_cycles() {
        for(int i=0;i<g.n;++i) {path={i};visit(i,i,1u<<i,0,0,false);}
        return cycles;
    }
    std::vector<Mask> fixed_states() const {
        std::vector<Mask> states;
        for(Mask x=0;x<(1u<<g.n);++x) {
            bool ok=true;
            for(int i=0;i<g.n;++i) {
                bool y=((x&g.p[i])==g.p[i]) && !(x&g.m[i]);
                if(y!=bool(x&(1u<<i))) {ok=false;break;}
            }
            if(ok) states.push_back(x);
        }
        return states;
    }
};

