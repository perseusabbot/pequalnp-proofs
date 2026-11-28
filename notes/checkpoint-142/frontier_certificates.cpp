// Independently check all published marked-case integer obstructions on the original board.
#define main checkpoint141_main
#include "../checkpoint-141/cover.cpp"
#undef main

struct Candidate { int id; Wide weight; int area; };

int main(int argc,char **argv) {
    try {
        check(argc==2,"Usage: certificate-check board < cases");
        Plane p(argv[1]);
        std::vector<int> ordinary;
        for(int j=0;j<int(p.boxes.size());++j) if(p.boxes[j].cells.size()<36) ordinary.push_back(j);
        int orbit,e,h0,h1,h2,value;
        std::string kind;
        while(std::cin>>orbit>>e>>h0>>h1>>h2>>kind>>value) {
            check(0<=e && e<int(ordinary.size()) && 0<=h0 && h0<h1 && h1<h2 && h2<168,"Invalid marks");
            Holes before; before.fill(true);
            for(int h:{h0,h1,h2}) {
                auto [a,b]=p.six[h];
                for(unsigned r=a;r;r&=r-1) for(unsigned c=b;c;c&=c-1)
                    before[p.index[std::countr_zero(r)][std::countr_zero(c)]]=false;
            }
            Weight weights{};
            Wide total=0;
            for(int i=0;i<336;i++) {
                check(bool(std::cin>>weights[i]) && weights[i]>=0 && weights[i]<=1000000 &&
                      (before[i] || !weights[i]),"Invalid initial weight");
                total+=weights[i];
            }
            auto after=before;
            Wide marked=0;
            for(int u:p.boxes[ordinary[e]].cells) {marked+=weights[u];after[u]=false;}
            check(marked*11>=total,"Ineligible heaviest member");
            int area=std::count(after.begin(),after.end(),true);
            Wide needed=total-marked;
            std::vector<Candidate> pool;
            for(int id:ordinary) {
                if(id==ordinary[e]) continue;
                Wide original=0,fresh=0;
                int size=0;
                for(int u:p.boxes[id].cells) {
                    original+=weights[u];
                    if(after[u]) {fresh+=weights[u];++size;}
                }
                if(size && original<=marked && fresh+9*marked>=needed) pool.push_back({id,fresh,size});
            }
            for(int round=0;round<25;round++) {
                Wide peak=0;int maxArea=0;
                for(auto c:pool) {peak=std::max(peak,c.weight);maxArea=std::max(maxArea,c.area);}
                auto old=pool.size();
                std::erase_if(pool,[&](const Candidate &c){return c.weight+9*peak<needed || c.area+9*maxArea<area;});
                if(pool.size()==old)break;
            }
            if(kind=="dual") {
                Weight w{}; Wide sum=0,cap=0;
                for(int i=0;i<336;i++) {
                    check(bool(std::cin>>w[i]) && w[i]>=0 && w[i]<=1000000 && (after[i] || !w[i]),"Invalid dual");
                    sum+=w[i];
                }
                for(auto c:pool) {
                    Wide load=0;
                    for(int u:p.boxes[c.id].cells)load+=w[u];
                    cap=std::max(cap,load);
                }
                check(sum>10*cap,"Failed strict inequality");
                std::cout<<orbit<<' '<<e<<" dual "<<sum<<' '<<cap<<' '<<pool.size()<<'\n';
            } else {
                if(kind=="cell") {
                    check(value>=0 && value<336 && after[value],"Cell is outside the residual");
                    for(auto c:pool) {
                        auto &cells=p.boxes[c.id].cells;
                        check(std::find(cells.begin(),cells.end(),value)==cells.end(),"Cell still has a companion");
                    }
                } else if(kind=="empty") {
                    check(pool.empty(),"A companion survived");
                } else if(kind=="weight") {
                    check(10LL*value<needed,"Claimed weight is insufficient");
                    for(auto c:pool)check(c.weight<=value,"Candidate exceeds weight bound");
                } else if(kind=="area") {
                    check(10LL*value<area,"Claimed area is insufficient");
                    for(auto c:pool)check(c.area<=value,"Candidate exceeds area bound");
                } else throw std::runtime_error("Unknown certificate kind");
                std::cout<<orbit<<' '<<e<<' '<<kind<<' '<<value<<' '<<pool.size()<<'\n';
            }
        }
    } catch(const std::exception &e) {std::cerr<<e.what()<<'\n';return 1;}
    return 0;
}
