// Included in the Checkpoint 148 Engine, after filter() and before solve().
// The proposal phase can look at an arbitrary subset of the live rectangles.
// The acceptance phase recomputes all loads before using a new vector.
void rebalance(const Holes &holes, Weight &w, std::vector<Choice> &c,
               int slots, Wide &total, int area) {
    if (!total || !area || c.empty()) return;
    constexpr int cap = 1000000;
    constexpr int cycles = FAST_PASS ? 8 : 12;
    constexpr int relaxation = FAST_PASS ? 10 : 17;
    const Wide target = Wide(slots)*cap + (FAST_PASS ? 2000 : 30000);
    int oldCap = 0;
    for (auto a : c) oldCap = std::max(oldCap, a.weight);
    if (total > Wide(slots)*oldCap) return;

    Weight x{};
    for (int u = 0; u < 336; ++u) if (holes[u])
        x[u] = int(Wide(w[u])*target/total);

    auto load = [&](int j) {
        const auto &b = compact[c[j].id];
        int result = 0;
        for (int t = 0; t < b.count; ++t) result += x[b.cells[t]];
        return result;
    };
    std::vector<int> active;
    for (int j = 0; j < int(c.size()); ++j)
        if (Wide(c[j].weight)*100*slots > (FAST_PASS ? 87 : 98)*total)
            active.push_back(j);

    for (int pass = 0; pass < 5; ++pass) {
        for (int step = 0; step < cycles; ++step) {
            for (int j : active) {
                const int excess = load(j) - cap;
                if (excess <= 0) continue;
                const int denominator = c[j].area * 10;
                const int decrease = int((Wide(relaxation)*excess + denominator-1)/denominator);
                const auto &b = compact[c[j].id];
                for (int t = 0; t < b.count; ++t) {
                    int u = b.cells[t];
                    x[u] = std::max(0, x[u] - decrease);
                }
            }
            // Only the remaining holes share the freed weight.
            Wide full = std::accumulate(x.begin(), x.end(), Wide(0));
            check(full <= target, "Rebalancing target exceeded");
            int increase = int((target-full)/area);
            for (int u = 0; u < 336; ++u) if (holes[u]) x[u] += increase;
        }

        // This complete scan, never the active set, determines the next cap.
        active.clear();
        int peak = 0;
        for (int j = 0; j < int(c.size()); ++j) {
            int y = load(j);
            peak = std::max(peak, y);
            if (y > (FAST_PASS ? 960000 : 990000)) active.push_back(j);
        }
        Wide full = std::accumulate(x.begin(), x.end(), Wide(0));
        if (full * oldCap > total * peak) {
            total = full;
            w = x;
            for (int j = 0; j < int(c.size()); ++j) c[j].weight = load(j);
            oldCap = peak;
            if (total > Wide(slots)*oldCap) return;
        }
    }
}
