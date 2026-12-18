#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>

#include "network.hpp"

bool favor_long_cycles=false;
bool favor_chords=false;
struct Score {
    int fixed, cycles, localized, chordless, unrepairable;
    std::vector<Mask> states;
    std::vector<std::vector<int>> paths;
    double value(int weight) const {
        double penalty=cycles;
        if(favor_long_cycles) for(const auto& c:paths) penalty+=std::max(0, 1<<(std::max(0,5-int(c.size()))));
        if(favor_chords)penalty+=20*chordless+3*unrepairable;
        return weight*fixed+penalty+0.12*std::log2(1+localized);
    }
};
Score score(const Network& g) {
    Scorer s(g); auto states=s.fixed_states(); int cycles=s.bad_cycles();
    int chordless=0,unrepairable=0;
    for(const auto& c:s.paths){bool chord=false,repair=false;
        for(unsigned k=0;k<c.size();++k){int j=c[k],i=c[(k+1)%c.size()];bool negative=bool(g.m[i]&(1u<<j));
            for(int v:c)if(v!=i&&v!=j&&((g.p[v]|g.m[v])&(1u<<j))){chord=true;if(bool(g.m[v]&(1u<<j))!=negative)repair=true;}
        }
        chordless+=!chord;unrepairable+=!repair;
    }
    return {int(states.size()),cycles,s.localized,chordless,unrepairable,std::move(states),std::move(s.paths)};
}

void random_edit(Network& h, std::mt19937& rng) {
    int i=rng()%h.n, j=rng()%h.n;
    if(i==j) return;
    Mask bit=1u<<j;
    int old=(h.p[i]&bit)?1:(h.m[i]&bit)?2:0;
    int next=(old+1+rng()%2)%3;
    h.p[i]&=~bit;h.m[i]&=~bit;
    if(next==1)h.p[i]|=bit;
    if(next==2)h.m[i]|=bit;
}

void targeted_edit(Network& h,const Score& s,std::mt19937& rng) {
    int n=h.n;
    if(s.fixed && (!s.cycles || rng()%2)) {
        Mask x=s.states[rng()%s.states.size()];
        int i=rng()%n;
        if(x&(1u<<i)) {
            int j=rng()%n;
            if(i==j)return;
            Mask bit=1u<<j;
            h.p[i]&=~bit;h.m[i]&=~bit;
            if(x&bit)h.m[i]|=bit;else h.p[i]|=bit;
        } else {
            h.p[i]&=x;h.m[i]&=~x;
        }
    } else if(s.cycles) {
        const auto& c=s.paths[rng()%s.paths.size()];
        int k=c.size(), a=rng()%k, b=rng()%k;
        int i=c[a], pred=c[(a+k-1)%k];
        if(rng()%3==0) {
            h.p[i]&=~(1u<<pred);h.m[i]&=~(1u<<pred);
            return;
        }
        if(a==b)return;
        int j=c[b], otherpred=c[(b+k-1)%k];
        Mask pos=h.p[j]&~(1u<<otherpred)&~(1u<<pred)&~(1u<<i);
        Mask neg=h.m[j]&~(1u<<otherpred)&~(1u<<pred)&~(1u<<i);
        Mask bits=pos|neg;
        if(!bits)return;
        int source=std::countr_zero(bits);
        for(int z=rng()%std::popcount(bits);z>0;--z){bits&=bits-1;source=std::countr_zero(bits);}
        Mask bit=1u<<source;
        h.p[i]&=~bit;h.m[i]&=~bit;
        if(pos&bit)h.m[i]|=bit;else h.p[i]|=bit;
    } else random_edit(h,rng);
}

bool try_expand(const Network& g,const Score& s,const std::string& output){
    if(s.fixed||s.cycles!=1||g.n>10)return false;
    const auto& c=s.paths[0];
    for(unsigned t=0;t<c.size();++t){int j=c[t],i=c[(t+1)%c.size()];bool old=bool(g.m[i]&(1u<<j));
        for(int k:c){if(k==i||k==j||!((g.p[k]|g.m[k])&(1u<<j)))continue;
            bool chord=bool(g.m[k]&(1u<<j));
            if(old!=chord){Network h=g;int a=h.n++;h.p[a]=1u<<j;
                for(int v=0;v<g.n;++v){if(g.p[v]&(1u<<j))h.p[v]|=1u<<a;if(g.m[v]&(1u<<j))h.m[v]|=1u<<a;}
                auto z=score(h);if(!z.fixed&&!z.cycles){write(h,output);std::cout<<"Solved by one copy, n="<<h.n<<std::endl;return true;}
            }
            if(g.n<=9){Network h=g;int a=h.n++,b=h.n++;bool negA=!chord;
                (negA?h.m[a]:h.p[a])=(1u<<j)|(1u<<b);h.p[b]=1u<<j;
                h.p[i]&=~(1u<<j);h.m[i]&=~(1u<<j);((old^negA)?h.m[i]:h.p[i])|=1u<<a;
                (chord?h.m[k]:h.p[k])|=1u<<b;
                auto z=score(h);if(!z.fixed&&!z.cycles){write(h,output);std::cout<<"Solved by signed expansion, n="<<h.n<<std::endl;return true;}
            }
        }
    }
    return false;
}

int main(int argc,char** argv) {
    if(argc<5) return 2;
    int n=std::stoi(argv[1]), seconds=std::stoi(argv[2]), seed=std::stoi(argv[3]);
    std::string output=argv[4];
    std::mt19937 rng(seed);
    auto end=std::chrono::steady_clock::now()+std::chrono::seconds(seconds);
    double global=1e9;
    Network seedNetwork{};
    favor_long_cycles=argc>6;favor_chords=argc>7;
    if(argc>5){std::ifstream in(argv[5]);in>>seedNetwork.n;for(int i=0;i<seedNetwork.n;++i)in>>seedNetwork.p[i]>>seedNetwork.m[i];}
    Network best{};
    auto rand01=[&](){return std::generate_canonical<double,32>(rng);};
    for(int restart=0;std::chrono::steady_clock::now()<end;++restart) {
        Network g=ruet();
        while(g.n>n) {
            int i=4+rng()%(g.n-4), j=rng()%g.n;
            if(i==j) continue;
            g=merge(g,i,j,rng);
        }
        if(restart==0 && seedNetwork.n==n)g=seedNetwork;
        if(restart%3 && global<1e9) g=best;
        int weight=2+rng()%12;
        Score s=score(g);
        for(int step=0;step<10000 && std::chrono::steady_clock::now()<end;++step) {
            double objective=s.value(5);
            if(objective<global) {
                global=objective;best=g;
                std::cout<<"n="<<n<<" score="<<global<<" fixed="<<s.fixed<<" cycles="<<s.cycles<<" restart="<<restart<<" step="<<step<<std::endl;
                write(g,output+".best");
            }
            if(s.fixed==0 && s.cycles==0) {write(g,output);return 0;}
            if(favor_chords && !s.fixed && s.cycles==1 && s.chordless==0 && try_expand(g,s,output))return 0;
            Network h=g;
            if(rng()%4) targeted_edit(h,s,rng); else random_edit(h,rng);
            if(rng()%20==0) random_edit(h,rng);
            bool dense=false;
            for(int i=0;i<n;++i)if(std::popcount(h.p[i]|h.m[i])>(favor_long_cycles?8:6))dense=true;
            if(dense)continue;
            Score t=score(h);
            double temp=0.05+(favor_chords?4.5:(favor_long_cycles?2.5:1.1))*(1.0-double(step)/10000);
            double delta=t.value(weight)-s.value(weight);
            if(delta<=0 || rand01()<std::exp(-delta/temp)) {g=h;s=t;}
        }
    }
    return 1;
}
