// Split a cover by its heaviest ordinary rectangle, then search the residual.
#define main checkpoint141_main
#include "../checkpoint-141/cover.cpp"
#undef main

int main(int argc, char **argv) {
    try {
        check(argc == 2, "Usage: frontier board < root-and-marks");
        Plane board(argv[1]);
        std::vector<int> ordinary;
        for (int i = 0; i < int(board.boxes.size()); ++i) {
            if (board.boxes[i].cells.size() < 36) ordinary.push_back(i);
        }
        check(ordinary.size() == 25067 && std::is_sorted(ordinary.begin(), ordinary.end(),
              [&](int a, int b) { return board.boxes[a].axes < board.boxes[b].axes; }),
              "Ordinary rectangles are not in canonical order");
        int slots;
        check(bool(std::cin >> slots) && slots >= 1 && slots <= 11, "Invalid slot count");
        Holes holes{};
        for (int r = 0; r < 21; ++r) {
            unsigned mask;
            check(bool(std::cin >> mask) && !(mask & ~board.rows[r]), "Invalid residual row");
            for (unsigned u = mask; u; u &= u-1) holes[board.index[r][std::countr_zero(u)]] = true;
        }
        Weight weights{};
        for (int i = 0; i < 336; ++i) {
            check(bool(std::cin >> weights[i]) && weights[i] >= 0 && weights[i] <= 1000000 &&
                  (holes[i] || weights[i] == 0), "Invalid root weight");
        }
        Wide total = std::accumulate(weights.begin(), weights.end(), Wide(0));
        check(total > 0, "Empty root weight");
        std::vector<Wide> loads;
        for (int id : ordinary) {
            Wide load = 0;
            for (int cell : board.boxes[id].cells) load += weights[cell];
            loads.push_back(load);
        }
        int e;
        while (std::cin >> e) {
            check(e >= 0 && e < int(ordinary.size()) && slots * loads[e] >= total, "Ineligible mark");
            int mark = ordinary[e];
            auto next = holes;
            for (int cell : board.boxes[mark].cells) next[cell] = false;
            const Wide floor = total - loads[e] - (slots - 2) * loads[e];
            std::vector<int> pool;
            for (int j = 0; j < int(ordinary.size()); ++j) {
                if (j == e || loads[j] > loads[e]) continue;
                if (floor > 0) {
                    Wide fresh = 0;
                    for (int u : board.boxes[ordinary[j]].cells) if (next[u]) fresh += weights[u];
                    if (fresh < floor) continue;
                }
                pool.push_back(ordinary[j]);
            }
            Engine engine(board, true);
            bool covered = engine.solve(next, weights, pool, slots-1);
            std::cout << (covered ? "COVER" : "EXCLUDED") << ' ' << e << ' '
                      << loads[e] << ' ' << pool.size() << ' ' << engine.nodes << ' '
                      << engine.terminal << ' ' << engine.emptyCell << ' ' << engine.branch;
            if (covered) {
                auto remainder = next;
                check(int(engine.witness.size()) <= slots-1, "Residual cover exceeds budget");
                for (int i : engine.witness) {
                    check(std::binary_search(pool.begin(),pool.end(),i), "Witness left the allowed pool");
                    for (int u : board.boxes[i].cells) remainder[u] = false;
                    std::cout << ' ' << board.boxes[i].axes[0] << ' ' << board.boxes[i].axes[1];
                }
                check(std::none_of(remainder.begin(),remainder.end(),[](bool v) { return v; }),
                      "Witness left a cell uncovered");
            }
            std::cout << std::endl;
        }
    } catch (const std::exception &err) { std::cerr << err.what() << '\n'; return 1; }
    return 0;
}
