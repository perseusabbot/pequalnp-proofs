// Exhaustive set covering on the original board, with nonnegative dual weights.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Weight = std::array<int, 336>;
using Holes = std::array<bool, 336>;
using Box = std::array<unsigned, 2>;
using Wide = std::int64_t;
static void check(bool ok,const char *msg) { if (!ok) throw std::runtime_error(msg); }

struct Rectangle {
    Box axes;
    std::vector<int> cells;
};
struct Plane {
    std::array<unsigned,21> rows{};
    std::array<std::array<int,21>,21> index{};
    std::vector<Rectangle> boxes;
    std::vector<Box> six;
    explicit Plane(const char *path) {
        std::ifstream input(path);
        int count=0;
        for (int p=0;p<21;++p) {
            check(bool(input>>rows[p]) && std::popcount(rows[p])==16,"Invalid matrix");
            for (int q=0;q<21;++q) if (rows[p]>>q&1) index[p][q]=count++;
        }
        check(count==336,"Invalid cell count");
        std::vector<unsigned> meets(1u<<21);
        meets[0]=(1u<<21)-1;
        for(unsigned a=1;a<meets.size();++a) {
            unsigned b=meets[a]=meets[a&(a-1)] & rows[std::countr_zero(a)];
            if(!b) continue;
            unsigned closure=0;
            for(int p=0;p<21;++p) if ((rows[p]&b)==b) closure|=1u<<p;
            if(closure!=a) continue;
            Rectangle r{{a,b},{}};
            for(unsigned u=a;u;u&=u-1)
                for(unsigned v=b;v;v&=v-1)
                    r.cells.push_back(index[std::countr_zero(u)][std::countr_zero(v)]);
            if(r.cells.size()==36) six.push_back(r.axes);
            boxes.push_back(std::move(r));
        }
        check(boxes.size()==25235 && six.size()==168,"Wrong maximal inventory");
    }
};
struct Choice { int id; Wide weight; int area; };
struct Engine {
    const Plane &p;
    std::uint64_t nodes=0, terminal=0, emptyCell=0, branch=0;
    std::vector<int> witness;
    bool strengthen;
    explicit Engine(const Plane &plane,bool extra):p(plane),strengthen(extra) {}
    // Try new integer dual witnesses by lowering the weights on a heaviest rectangle.
    // Every tested inequality uses exact loads over the whole remaining pool.
    bool dualBound(const Holes &holes,const Weight &seed,const std::vector<Choice> &c,
                   const std::array<std::vector<int>,336> &postings,int slots) const {
        Weight w{};
        Wide total=0;
        Wide peak=0;
        for(int u=0;u<336;++u) if(holes[u]) peak=std::max<Wide>(peak,seed[u]);
        for(int u=0;u<336;++u) if(holes[u]) {
            w[u]=peak ? 12000+int(1000000LL*seed[u]/peak) : 1000000;
            total+=w[u];
        }
        std::vector<Wide> loads(c.size());
        for(int u=0;u<336;++u) if(holes[u]) for(int j:postings[u]) loads[j]+=w[u];
        for(int round=0;round<96;++round) {
            int best=int(std::max_element(loads.begin(),loads.end())-loads.begin());
            if(total>Wide(slots)*loads[best]) return true;
            for(int u:p.boxes[c[best].id].cells) if(holes[u]) {
                int dec=w[u]/(round<20?5:round<52?10:18);
                if(!dec) continue;
                total-=dec;w[u]-=dec;
                for(int j:postings[u]) loads[j]-=dec;
            }
        }
        return false;
    }
    // Choosing b leaves at most slots-1 other members to supply the remaining load.
    bool filter(std::vector<Choice> &choices,Wide total,int area,int slots) {
        Wide cap=0;
        int maxArea=0;
        for(auto c:choices) {cap=std::max(cap,c.weight);maxArea=std::max(maxArea,c.area);}
        if(total>cap*slots || area>maxArea*slots) return false;
        std::erase_if(choices,[&](const Choice &c){
            return c.weight + cap*(slots-1)<total || c.area+maxArea*(slots-1)<area || c.area==0;
        });
        return !choices.empty();
    }
    bool solve(const Holes &holes,const Weight &initial,const std::vector<int> &allowed,int slots) {
        Weight w=initial;
        Wide total=0;
        int area=0;
        for(int u=0;u<336;++u) if(holes[u]) {total+=w[u];++area;} else w[u]=0;
        std::vector<Choice> c;
        c.reserve(allowed.size());
        for(int i:allowed) {
            Wide weight=0;int count=0;
            for(int u:p.boxes[i].cells) {weight+=w[u];count+=holes[u];}
            c.push_back({i,weight,count});
        }
        return visit(holes,w,std::move(c),slots,total,area);
    }
    bool visit(const Holes &holes,Weight w,std::vector<Choice> c,int slots,Wide total,int area) {
        ++nodes;
        if(!area) return true;
        if(!slots || c.empty()) return false;
        for(auto a:c) if(a.area==area) {witness.push_back(a.id);return true;}
        if(!filter(c,total,area,slots)) {++terminal;return false;}
        // Raise individual weights while maintaining the same bound for every live rectangle.
        std::array<std::vector<int>,336> postings;
        std::vector<int> uncovered;
        for(int i=0;i<336;++i) if(holes[i]) uncovered.push_back(i);
        for(int round=0;round<3;++round) {
            Wide cap=0;
            for(int u:uncovered) postings[u].clear();
            for(int j=0;j<int(c.size());++j) {
                cap=std::max(cap,c[j].weight);
                for(int u:p.boxes[c[j].id].cells) if(holes[u]) postings[u].push_back(j);
            }
            std::sort(uncovered.begin(),uncovered.end(),[&](int a,int b){
                return std::pair(postings[a].size(),a)<std::pair(postings[b].size(),b);
            });
            if(postings[uncovered.front()].empty()) {++emptyCell;return false;}
            if(round==2 || cap==0) break;
            Wide before=total;
            for(int u:uncovered) {
                Wide slack=cap;
                for(int j:postings[u]) slack=std::min(slack,cap-c[j].weight);
                if(slack==0) continue;
                check(slack<=std::numeric_limits<int>::max()-w[u],"Weight representation exceeded");
                w[u]+=int(slack);total+=slack;
                if(total>Wide(slots)*cap) {++terminal;return false;}
                for(int j:postings[u]) c[j].weight+=slack;
            }
            if(before==total) break;
            auto old=c.size();
            if(!filter(c,total,area,slots)) {++terminal;return false;}
            if(c.size()==old) break;
        }
        int pivot=uncovered.front();
        std::vector<int> trial=postings[pivot];
        std::sort(trial.begin(),trial.end(),[&](int a,int b){return c[a].weight>c[b].weight;});
        if(strengthen && slots<10) {
            std::vector<int> heavy;
            for(int j=0;j<int(c.size());++j) if(c[j].weight*slots>=total) heavy.push_back(j);
            if(heavy.size()<trial.size()) {
                trial.swap(heavy);
                std::sort(trial.begin(),trial.end(),[&](int a,int b){return c[a].weight>c[b].weight;});
            }
            if(c.size()>150 && trial.size()>8 && dualBound(holes,w,c,postings,slots)) {
                ++terminal;return false;
            }
        }
        std::vector<bool> removed(c.size());
        ++branch;
        for(int j:trial) {
            removed[j]=true;
            Holes next=holes;
            std::vector<Choice> pool=c;
            for(int u:p.boxes[c[j].id].cells) if(holes[u]) {
                next[u]=false;
                for(int k:postings[u]) {pool[k].weight-=w[u];--pool[k].area;}
            }
            int count=0;
            for(int k=0;k<int(c.size());++k) if(!removed[k]) pool[count++]=pool[k];
            pool.resize(count);
            if(visit(next,w,std::move(pool),slots-1,total-c[j].weight,area-c[j].area)) {
                witness.push_back(c[j].id);return true;
            }
        }
        return false;
    }
};
int main(int argc,char **argv) {
    try {
        check(argc==2 || (argc==3 && std::string(argv[2])=="--tight"),"Usage: cover board [--tight] < cases");
        Plane p(argv[1]);
        int id,slots,areaCap,numWeights;
        while(std::cin>>id>>slots>>areaCap>>numWeights) {
            check(slots>=0 && slots<=15 && areaCap>=1 && areaCap<=36 && numWeights>=1,"Invalid case header");
            Holes holes{}; std::array<unsigned,21> masks;
            for(int i=0;i<21;++i) {
                check(bool(std::cin>>masks[i]) && !(masks[i]&~p.rows[i]),"Invalid residual");
                for(unsigned r=masks[i];r;r&=r-1) holes[p.index[i][std::countr_zero(r)]]=true;
            }
            std::vector<int> pool;
            for(int k=0;k<int(p.boxes.size());++k) if(int(p.boxes[k].cells.size())<=areaCap) pool.push_back(k);
            Weight w{};Engine eng(p,argc==3);
            for(int j=0;j<numWeights;++j) {
                for(int k=0;k<336;++k) {
                    check(bool(std::cin>>w[k]) && w[k]>=0 && w[k]<=1000000 && (holes[k]||!w[k]),"Bad root weight");
                }
                Wide total=std::accumulate(w.begin(),w.end(),Wide(0));Wide cap=0;
                std::vector<Wide> loads;
                for(int q:pool) {
                    Wide load=0;for(int u:p.boxes[q].cells) load+=w[u];
                    loads.push_back(load);cap=std::max(cap,load);
                }
                std::vector<int> fresh;
                for(int k=0;k<int(pool.size());++k) if(loads[k]+(slots-1)*cap>=total) fresh.push_back(pool[k]);
                pool.swap(fresh);
            }
            bool yes=eng.solve(holes,w,pool,slots);
            std::cout<<(yes?"COVER":"EXCLUDED")<<" "<<id<<" "<<eng.nodes<<" "<<eng.terminal<<" "
                     <<eng.emptyCell<<" "<<eng.branch<<" "<<pool.size();
            if(yes) {
                std::array<unsigned,21> hit{};
                for(auto i:eng.witness) {
                    auto [a,b]=p.boxes[i].axes;
                    for(unsigned u=a;u;u&=u-1) hit[std::countr_zero(u)]|=b;
                    std::cout<<" "<<a<<" "<<b;
                }
                check(int(eng.witness.size())<=slots,"Too many rectangles");
                for(int r=0;r<21;++r) check(!(masks[r]&~hit[r]) && !(hit[r]&~p.rows[r]),"Invalid witness");
            }
            std::cout<<std::endl;
        }
    } catch(const std::exception &e) {std::cerr<<e.what()<<'\n';return 1;}
}
