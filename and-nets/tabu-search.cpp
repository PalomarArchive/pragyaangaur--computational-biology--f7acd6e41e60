#include <algorithm>
#include <chrono>
#include <cmath>
#include <iostream>
#include "network.hpp"

struct Value {
    int fixed, cycles, localized;
    double score(int weight) const {
        return weight*fixed + cycles + 0.05*std::log2(1+localized);
    }
};

Value evaluate(const Network& graph) {
    Scorer scorer(graph);
    const auto fixed = scorer.fixed_states();
    const int cycles = scorer.bad_cycles();
    return {int(fixed.size()),cycles,scorer.localized};
}

int sign(const Network& graph, int i, int j) {
    Mask bit=1u<<j;
    return graph.p[i]&bit ? 1 : graph.m[i]&bit ? 2 : 0;
}

void set_sign(Network& graph, int i, int j, int value) {
    Mask bit=1u<<j;
    graph.p[i]&=~bit;
    graph.m[i]&=~bit;
    if(value==1) graph.p[i]|=bit;
    if(value==2) graph.m[i]|=bit;
}

int main(int argc,char** argv) {
    if(argc!=5)return 2;
    Network seed{};
    std::ifstream in(argv[1]);in>>seed.n;
    for(int i=0;i<seed.n;++i)in>>seed.p[i]>>seed.m[i];
    const auto end=std::chrono::steady_clock::now()+std::chrono::seconds(std::stoi(argv[2]));
    std::mt19937 rng(std::stoi(argv[3]));
    std::string output=argv[4];
    Network global=seed;
    auto global_value=evaluate(seed);
    for(int restart=0;std::chrono::steady_clock::now()<end;++restart) {
        Network current=restart%4==0?seed:global;
        int tabu[12][12][3]{};
        int weight=3+rng()%14;
        auto current_value=evaluate(current);
        for(int step=1;step<=1000 && std::chrono::steady_clock::now()<end;++step) {
            Network next=current;
            Value best{};
            double best_score=1e30;
            int chosen_i=-1,chosen_j=-1,old_sign=-1;
            for(int i=0;i<current.n;++i)for(int j=0;j<current.n;++j)if(i!=j) {
                int old=sign(current,i,j);
                for(int value=0;value<3;++value)if(value!=old) {
                    Network candidate=current;
                    set_sign(candidate,i,j,value);
                    if(std::popcount(candidate.p[i]|candidate.m[i])>7)continue;
                    auto measured=evaluate(candidate);
                    if(!measured.fixed&&!measured.cycles) {
                        write(candidate,output);std::cout<<"Witness found at restart "<<restart<<" step "<<step<<std::endl;return 0;
                    }
                    if(tabu[i][j][value]>step && measured.score(8)>=global_value.score(8))continue;
                    double objective=measured.score(weight)+0.01*std::generate_canonical<double,32>(rng);
                    if(objective<best_score) {
                        best_score=objective;best=measured;next=candidate;
                        chosen_i=i;chosen_j=j;old_sign=old;
                    }
                }
            }
            if(chosen_i<0)break;
            tabu[chosen_i][chosen_j][old_sign]=step+5+rng()%20;
            current=next;current_value=best;
            if(current_value.score(8)<global_value.score(8)) {
                global=current;global_value=current_value;write(global,output+".best");
                std::cout<<"best fixed="<<global_value.fixed<<" cycles="<<global_value.cycles<<" restart="<<restart<<" step="<<step<<std::endl;
            }
        }
    }
    return 1;
}
