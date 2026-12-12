// Reuse the same engine. The Python driver verifies the additional orbit
// labels on the pool and checks the 12-slot weights before each call.
#define main ordinary_search
#include "search.cpp"
#undef main

int main(int argc, char **argv) {
    try {
        check(argc == 2 || argc == 3, "Usage: orbits board [specific-representative]");
        Plane board(argv[1]);
        std::vector<int> ids;
        for (int i=0; i<int(board.boxes.size()); ++i)
            if (board.boxes[i].cells.size()<36) ids.push_back(i);
        check(ids.size()==25067 && std::is_sorted(ids.begin(), ids.end(),
              [&](int i,int j){return board.boxes[i].axes < board.boxes[j].axes;}),
              "Unexpected ordering");
        Holes holes{};
        Weight w{};
        for (int u=0; u<336; ++u) {
            int x=number(std::cin,-1,1000000,"Invalid weight");
            holes[u]=(x>=0);
            w[u]=std::max(0,x);
        }
        Wide total=std::accumulate(w.begin(),w.end(),Wide(0));
        std::vector<int> orbit(ids.size()), loads(ids.size()), pool, trial;
        for (int j=0; j<int(ids.size()); ++j) {
            orbit[j]=number(std::cin,-1,j,"Invalid orbit label");
            if (orbit[j]<0) continue;
            for (int u:board.boxes[ids[j]].cells) loads[j]+=w[u];
            check(orbit[orbit[j]]==orbit[j] && loads[j]==loads[orbit[j]],"Unequal orbit");
            pool.push_back(j);
            if (orbit[j]==j && 12LL*loads[j]>=total) trial.push_back(j);
        }
        std::cin >> std::ws;
        check(std::cin.eof() && total>0, "Trailing data or empty demand");
        std::sort(trial.begin(),trial.end(),[&](int i,int j) {
            return loads[i]!=loads[j] ? loads[i]>loads[j] : i<j;
        });
        Engine engine(board);
        engine.single=true;
        std::vector<bool> retired(ids.size());
        int selected = -1;
        if (argc == 3) {
            selected = std::stoi(argv[2]);
            check(std::find(trial.begin(), trial.end(), selected) != trial.end(),
                  "Selected representative is not a trial");
        }
        for (int j:trial) {
            if (selected >= 0 && j != selected) {
                retired[j] = true;
                continue;
            }
            Holes next=holes;
            Weight alt=w;
            for(int u:board.boxes[ids[j]].cells) {
                next[u]=false;
                alt[u]=0;
            }
            std::vector<int> live;
            for(int k:pool) if(k!=j && !retired[orbit[k]]) live.push_back(ids[k]);
            if(engine.solve(next,alt,live,11)) {
                std::cout<<"COVER "<<j;
                for (int h:engine.witness)
                    std::cout<<' '<<board.boxes[h].axes[0]<<' '<<board.boxes[h].axes[1];
                std::cout<<std::endl;
                return 0;
            }
            retired[j]=true;
        }
        std::cout<<(selected >= 0 ? "BRANCH_EXCLUDED " : "EXCLUDED ")<<(selected >= 0 ? std::size_t(selected) : trial.size())<<' '<<pool.size()<<' '<<engine.nodes<<' '
                 <<engine.terminal<<' '<<engine.emptyCell<<' '<<engine.branch<<std::endl;
        return 0;
    } catch(const std::exception &err) {
        std::cerr<<err.what()<<std::endl;
        return 1;
    }
}
