// Lower and upper degree tests for 11 or 12 maximum rectangles in the one-hole search.
// Use the earlier exact profile search after the new, stronger root filtering.
#define main previous_degree_main
#include "../checkpoint-138/degree_search.cpp"
#undef main

#include <numeric>

struct NearSearch : Search {
    Mask tightRows = 0, tightCols = 0;
    int minimumSum = 0;

    // Derive line degrees from point degrees. Subsequent increments to a point
    // can only decrease the degrees of lines through that point.
    void extend(Degrees d, const Degrees &low, int units) {
        int tight = 0;
        for (int j = 21; j < labels; ++j) {
            int sum = 0;
            for (int i : site[j].opposite)
                sum += d[i];
            if (sum % 2)
                throw std::runtime_error("Invalid parity code");
            int value = budget - sum/2;
            if (value < low[j])
                return;
            if (value == 3 && (tightCols >> (j-21) & 1) && ++tight > 1)
                return;
            d[j] = value;
        }
        place(d, low, units, 0);
    }

    void nearProfiles(const Degrees &low) {
        profiles.clear();
        int extra = 6*budget - minimumSum;
        if (extra < -1)
            return;
        Mask parity = 0;
        for (int i = 0; i < 21; ++i)
            parity |= Mask(low[i] & 1) << i;
        // Round each baseline up to the chosen parity. A single tight row may
        // instead have degree three, replacing its rounded baseline of five.
        for (Mask code : parityMasks) {
            Mask diff = parity ^ code;
            int free = extra - std::popcount(diff);
            if (free < -2)
                continue;
            if (free % 2)
                throw std::runtime_error("Odd number of free memberships");
            Degrees d = low;
            for (Mask u = diff; u; u &= u-1)
                ++d[std::countr_zero(u)];
            if (free >= 0)
                extend(d, low, free/2);
            for (Mask u = diff & tightRows; u; u &= u-1) {
                int i = std::countr_zero(u);
                d[i] -= 2;
                extend(d, low, free/2+1);
                d[i] += 2;
            }
        }
        std::erase_if(profiles, [&](const Profile &p) {
            int tight = 0;
            for (Mask u = tightCols; u; u &= u-1)
                if (p.value[21+std::countr_zero(u)] == 3 && ++tight > 1)
                    return true;
            return false;
        });
        // If the permitted tight row was subsequently raised, its profile
        // may have been generated again via the original baseline.
        std::sort(profiles.begin(), profiles.end(),
                  [](const Profile &x, const Profile &y){ return x.value < y.value; });
        profiles.erase(std::unique(profiles.begin(), profiles.end(),
                      [](const Profile &x, const Profile &y){ return x.value == y.value; }),
                      profiles.end());
    }

    int comparisons = 0;
    int nonemptyChecks = 0;

    // Reconstruct a sample of roots the slower way, without the new parity
    // shortcut. Filter the old unrestricted profile list only after generation.
    void compareProfiles(Degrees low) {
        auto optimized = std::move(profiles);
        for (Mask u = tightRows; u; u &= u-1)
            low[std::countr_zero(u)] = 3;
        makeProfiles(low);
        std::vector<Degrees> broad;
        for (const auto &p : profiles) {
            int rows = 0, cols = 0;
            for (int i = 0; i < 21; ++i) {
                rows += (tightRows >> i & 1) && p.value[i] == 3;
                cols += (tightCols >> i & 1) && p.value[i+21] == 3;
            }
            if (rows <= 1 && cols <= 1)
                broad.push_back(p.value);
        }
        std::sort(broad.begin(), broad.end());
        if (broad.size() != optimized.size())
            throw std::runtime_error("Different profile counts");
        for (unsigned i = 0; i < broad.size(); ++i)
            if (broad[i] != optimized[i].value)
                throw std::runtime_error("Different degree sequences");
        ++comparisons;
        nonemptyChecks += !optimized.empty();
        profiles = std::move(optimized);
    }

    void localTriples(const State &initial, int i) {
        auto &l = site[i];
        unsigned target = initial.missing[i];
        auto &ts = triples[i];
        ts.clear();
        if (l.min[target] != 3)
            return;
        for (unsigned a = 0; a < l.local.size(); ++a)
            for (unsigned b = 0; b < a; ++b)
                for (unsigned c = 0; c < b; ++c) {
                    auto [i1,s1] = l.local[a];
                    auto [i2,s2] = l.local[b];
                    auto [i3,s3] = l.local[c];
                    if (target & ~(s1 | s2 | s3))
                        continue;
                    Family t;
                    t.add(i1);
                    t.add(i2);
                    t.add(i3);
                    if (t.subset(initial.available))
                        ts.push_back(t);
                }
    }

    int attempted = 0, feasible = 0;

    bool checkHole(int row, int col, const std::array<Mask, labels> &prefill, bool auditOnly) {
        State initial{};
        initial.left = budget;
        initial.available = all.minus(site[row].through & site[col].through);
        Degrees low{};
        tightRows = tightCols = 0;
        minimumSum = 0;
        for (int i = 0; i < labels; ++i) {
            auto &l = site[i];
            Mask z = l.zeros & ~prefill[i];
            if (i == row)
                z &= ~(1u << (col-21));
            if (i == col)
                z &= ~(1u << row);
            unsigned target = compact(z, l.zeros);
            initial.missing[i] = target;
            low[i] = l.min[target];
            if (std::popcount(z) >= 15) {
                if (low[i] != 3)
                    throw std::runtime_error("Unexpected local degree");
                if (i < 21) {
                    tightRows |= 1u << i;
                    low[i] = 4;
                } else {
                    tightCols |= 1u << (i-21);
                }
            }
            if (i < 21)
                minimumSum += low[i];
        }
        nearProfiles(low);
        bool sample = ++attempted % 13331 == 1;
        if (!profiles.empty() && ++feasible % 521 == 1)
            sample = true;
        if (sample)
            compareProfiles(low);
        if (profiles.empty() || auditOnly)
            return false;
        for (int i = 0; i < labels; ++i)
            localTriples(initial, i);
        std::vector<int> ids(profiles.size());
        std::iota(ids.begin(), ids.end(), 0);
        return solve(initial, ids);
    }

    void runNear(bool auditOnly, int maxCount) {
        board();
        budget = maxCount;
        minimum = 0;
        int count;
        if (!(std::cin >> count) || count <= 0)
            throw std::runtime_error("Missing pair count");
        for (int k = 0; k < count; ++k) {
            std::array<Mask, labels> prefill{};
            for (int i = 0; i < 21; ++i) {
                if (!(std::cin >> prefill[i]) || (prefill[i] & ~site[i].zeros))
                    throw std::runtime_error("Invalid prefill");
                for (Mask u = prefill[i]; u; u &= u-1)
                    prefill[21+std::countr_zero(u)] |= 1u << i;
            }
            states = 0;
            int holes = 0, survivors = 0, total = 0, largest = 0;
            for (int i = 0; i < 21; ++i)
                for (Mask u = site[i].zeros & ~prefill[i]; u; u &= u-1) {
                    int j = 21 + std::countr_zero(u);
                    ++holes;
                    if (checkHole(i, j, prefill, auditOnly)) {
                        std::cout << "COVER " << k << ' ' << i << ' ' << j-21;
                        answer.each([](int id){ std::cout << ' ' << id; });
                        std::cout << std::endl;
                        throw std::runtime_error("Unexpected completion");
                    }
                    if (!profiles.empty())
                        ++survivors;
                    total += profiles.size();
                    largest = std::max(largest, int(profiles.size()));
                }
            std::cout << k << ' ' << holes << ' ' << survivors << ' ' << total << ' '
                      << largest << ' ' << states << std::endl;
        }
        std::cout << "CHECKS " << comparisons << ' ' << nonemptyChecks << std::endl;
    }
};

int main(int argc, char **argv) {
    try {
        static NearSearch search;
        bool auditOnly = false;
        int maxCount = 12;
        for (int i = 1; i < argc; ++i) {
            std::string option = argv[i];
            if (option == "--profiles-only")
                auditOnly = true;
            else if (option == "--small-pair")
                maxCount = 11;
            else
                throw std::runtime_error("Unknown option");
        }
        search.runNear(auditOnly, maxCount);
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
