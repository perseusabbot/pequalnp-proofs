// Reweighted search for one marked ordinary rectangle, following Checkpoints
// 141 and 142. Build with c++ -O3 -std=c++20 marked.cpp -o marked.
// Usage: ./marked board < input
//   board: 21 incidence masks.
//   input: slots, 21 residual masks, 336 root weights, then one or more
//          queries (336 replacement weights followed by one mark).
// Each replacement vector must vanish off the residual AFTER the mark.
// Decisions and counters have the Checkpoint 142 format.
//
// Geometry, root eligibility and the initial pool use the original data.
// Only after the split do we replace the weights. Each pruning test computes
// an integer bound anew from all currently eligible choices. No assumption
// on the quality, origin or optimality of the replacement weights is needed.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

// -DREFERENCE retains the entire Checkpoint 141 solver without changes.
#ifdef REFERENCE
#define main checkpoint141_main
#include "../checkpoint-141/cover.cpp"
#undef main
#else
using Weight = std::array<int, 336>;
using Holes = std::array<bool, 336>;
using Box = std::array<unsigned, 2>;
using Bits = std::array<std::uint64_t, 6>;
using Wide = std::int64_t;
static_assert(std::numeric_limits<int>::max() >= 2147483647);

static void check(bool ok, const char *msg) {
    if (!ok) throw std::runtime_error(msg);
}

#endif

// Read whole decimal tokens. Reject missing, malformed or overflowing
// input before using it as a bit mask, array index or weight.
static int number(std::istream &in, int lo, int hi, const char *msg) {
    std::string token;
    check(bool(in >> token), msg);
    int x = 0;
    const char *end = token.data() + token.size();
    const auto r = std::from_chars(token.data(), end, x);
    check(r.ec == std::errc{} && r.ptr == end && lo <= x && x <= hi, msg);
    return x;
}

#ifndef REFERENCE
struct Rectangle {
    Box axes;
    std::vector<int> cells;
    Bits bits{};
};

struct Plane {
    std::array<unsigned, 21> rows{};
    std::array<std::array<int, 21>, 21> index{};
    std::vector<Rectangle> boxes;

    explicit Plane(const char *path) {
        std::ifstream input(path);
        int count = 0;
        for (int p = 0; p < 21; ++p) {
            rows[p] = number(input, 0, (1<<21)-1, "Invalid matrix row");
            check(std::popcount(rows[p]) == 16, "Invalid row size");
            for (int q = 0; q < 21; ++q)
                if (rows[p] >> q & 1) index[p][q] = count++;
        }
        input >> std::ws;
        check(input.eof() && !input.bad() && count == 336, "Invalid matrix");

        // For each nonempty row set, intersect its columns. The rectangle
        // is maximal exactly when taking all compatible rows gives it back.
        std::vector<unsigned> meets(1u<<21);
        meets[0] = (1u<<21)-1;
        int maxima = 0;
        for (unsigned a = 1; a < meets.size(); ++a) {
            unsigned b = meets[a] = meets[a&(a-1)] & rows[std::countr_zero(a)];
            if (!b) continue;
            unsigned closure = 0;
            for (int p = 0; p < 21; ++p)
                if ((rows[p]&b) == b) closure |= 1u<<p;
            if (closure != a) continue;
            Rectangle r{{a,b}, {}};
            for (unsigned u = a; u; u &= u-1)
                for (unsigned v = b; v; v &= v-1) {
                    int i = index[std::countr_zero(u)][std::countr_zero(v)];
                    r.cells.push_back(i);
                    r.bits[i/64] |= std::uint64_t{1} << (i%64);
                }
            if (r.cells.size() == 36) ++maxima;
            else check(r.cells.size() <= 28, "Unexpected ordinary rectangle size");
            boxes.push_back(std::move(r));
        }
        check(boxes.size() == 25235 && maxima == 168, "Wrong maximal inventory");
    }
};

// All initial ordinary loads are <= 28 * 1,000,000. The lifting step
// preserves the maximum load bound and branching only decreases loads.
// Products, sums and thresholds involving multiple loads use 64 bits.
struct Choice {
    int weight, id, area;
};

// Posting lists store positions in the current sorted pool, never more
// than 25,067 entries. Every pool is a subset of the initial inventory.
struct Posting {
    std::uint16_t *first, *last;
    std::uint16_t *begin() const { return first; }
    std::uint16_t *end() const { return last; }
    int size() const { return int(last-first); }
    void clear() { last = first; }
    void push_back(int j) { *last++ = std::uint16_t(j); }
};

struct Engine {
    const Plane &p;
    // Each active depth has a distinct slot count in [1,11], hence its own
    // postings. A list cannot be longer than in the full board inventory.
    using Lists = std::array<Posting, 336>;
    std::array<Lists, 12> storage;
    std::vector<std::uint16_t> entries;
    struct Compact {
        std::uint16_t cells[28];
        int count;
    };
    std::vector<Compact> compact;
    std::uint64_t nodes = 0, terminal = 0, emptyCell = 0, branch = 0;
    std::vector<int> witness;

    explicit Engine(const Plane &plane) : p(plane), compact(p.boxes.size()) {
        std::array<int, 336> counts{};
        for (int j = 0; j < int(p.boxes.size()); ++j) {
            const auto &box = p.boxes[j];
            if (box.cells.size() == 36) continue;  // Only ordinary choices.
            compact[j].count = int(box.cells.size());
            std::copy(box.cells.begin(), box.cells.end(), compact[j].cells);
            for (int u : box.cells) ++counts[u];
        }
        int width = std::accumulate(counts.begin(), counts.end(), 0);
        entries.resize(storage.size()*width);
        auto next = entries.data();
        for (auto &depth : storage) for (int u = 0; u < 336; ++u) {
            depth[u].first = next;
            next += counts[u];
        }
    }

    // Try extra integer weights by repeatedly lowering the load of a
    // heaviest rectangle. Reject only if the total exceeds the exact
    // largest load times the number of slots. Every term is <= 1,012,000.
    bool dualBound(const Holes &holes, const Weight &seed,
                   const std::vector<Choice> &c, const Lists &postings, int slots) const {
        Weight w{};
        Wide total = 0;
        int peak = 0;
        for (int u = 0; u < 336; ++u) if (holes[u]) peak = std::max(peak, seed[u]);
        for (int u = 0; u < 336; ++u) if (holes[u]) {
            w[u] = peak ? 12000 + int(1000000LL*seed[u]/peak) : 1000000;
            total += w[u];
        }
        std::vector<int> loads(c.size());
        for (int u = 0; u < 336; ++u) if (holes[u])
            for (int j : postings[u]) loads[j] += w[u];
        for (int round = 0; round < 96; ++round) {
            int peakLoad = 0;
            for (int load : loads) peakLoad = std::max(peakLoad, load);
            if (total > Wide(slots)*peakLoad) return true;
            int best = int(std::find(loads.begin(), loads.end(), peakLoad)-loads.begin());
            for (int u : p.boxes[c[best].id].cells) if (holes[u]) {
                int dec = w[u]/(round < 20 ? 5 : round < 52 ? 10 : 18);
                if (!dec) continue;
                total -= dec;
                w[u] -= dec;
                for (int j : postings[u]) loads[j] -= dec;
            }
        }
        return false;
    }

    // Selecting a rectangle leaves at most slots-1 companions. Even if
    // all of them achieve the current maxima, both area and weight must
    // suffice. Compact in order, dropping zero-area entries as well.
    bool filter(std::vector<Choice> &choices, Wide total, int area, int slots) {
        int cap = 0, maxArea = 0;
        for (auto a : choices) {
            cap = std::max(cap, a.weight);
            maxArea = std::max(maxArea, a.area);
        }
        if (total > Wide(cap)*slots || area > maxArea*slots) return false;
        Wide weightFloor = total - Wide(cap)*(slots-1);
        int areaFloor = std::max(1, area-maxArea*(slots-1));
        int count = 0;
        for (auto a : choices) {
            choices[count] = a;
            count += int(a.weight >= weightFloor) & int(a.area >= areaFloor);
        }
        choices.resize(count);
        return !choices.empty();
    }

    bool solve(const Holes &holes, const Weight &w, const std::vector<int> &allowed, int slots) {
        Wide total = std::accumulate(w.begin(), w.end(), Wide(0));
        int area = int(std::count(holes.begin(), holes.end(), true));
        std::vector<Choice> c;
        c.reserve(allowed.size());
        for (int i : allowed) {
            int weight = 0, count = 0;
            for (int u : p.boxes[i].cells) {
                weight += w[u];
                count += holes[u];
            }
            c.push_back({weight,i,count});
        }
        return visit(holes, w, std::move(c), slots, total, area);
    }

    bool visit(const Holes &holes, Weight w, std::vector<Choice> c, int slots, Wide total, int area) {
        ++nodes;
        if (!area) return true;
        if (!slots || c.empty()) return false;
        if (area <= 28) for (auto a : c) if (a.area == area) {
            witness.push_back(a.id);
            return true;
        }
        if (!filter(c, total, area, slots)) {
            ++terminal;
            return false;
        }
        auto &postings = storage[slots];
        std::vector<int> uncovered;
        Bits needed{};
        uncovered.reserve(area);
        for (int u = 0; u < 336; ++u) if (holes[u]) {
            uncovered.push_back(u);
            needed[u/64] |= std::uint64_t{1} << (u%64);
        }
        for (int round = 0; round < 3; ++round) {
            // Equivalent to an empty posting list on an uncovered cell,
            // but usually cheaper than constructing the lists.
            Bits reach{};
            for (auto a : c) {
                const auto &b = p.boxes[a.id].bits;
                for (int k = 0; k < 6; ++k) reach[k] |= b[k];
            }
            for (int k = 0; k < 6; ++k) if (needed[k] & ~reach[k]) {
                ++emptyCell;
                return false;
            }
            // Store all incidences. Only lists for holes are consulted.
            int cap = 0;
            for (auto &posting : postings) posting.clear();
            for (int j = 0; j < int(c.size()); ++j) {
                cap = std::max(cap, c[j].weight);
                const auto &b = compact[c[j].id];
                for (int k = 0; k < b.count; ++k) postings[b.cells[k]].push_back(j);
            }
            std::sort(uncovered.begin(), uncovered.end(), [&](int a, int b) {
                return std::pair(postings[a].size(), a) < std::pair(postings[b].size(), b);
            });
            if (round == 2 || cap == 0) break;
            // Raise one hole weight by the minimum slack in all the
            // rectangles containing it. This preserves the load cap.
            Wide before = total;
            for (int u : uncovered) {
                int slack = cap;
                for (int j : postings[u]) {
                    slack = std::min(slack, cap-c[j].weight);
                    if (!slack) break;
                }
                if (!slack) continue;
                w[u] += slack;
                total += slack;
                if (total > Wide(slots)*cap) {
                    ++terminal;
                    return false;
                }
                for (int j : postings[u]) c[j].weight += slack;
            }
            if (before == total) break;
            auto old = c.size();
            if (!filter(c, total, area, slots)) {
                ++terminal;
                return false;
            }
            if (c.size() == old) break;
        }

        // Any cover meets the rarest hole and includes a rectangle of at
        // least average weight. Either trial set suffices. Match the
        // Checkpoint 141 comparator, including its library-dependent ties.
        int pivot = uncovered.front();
        std::vector<int> trial(postings[pivot].begin(), postings[pivot].end());
        auto heavier = [&](int a, int b) { return c[a].weight > c[b].weight; };
        std::sort(trial.begin(), trial.end(), heavier);
        if (slots < 10) {
            std::vector<int> heavy;
            for (int j = 0; j < int(c.size()); ++j)
                if (Wide(c[j].weight)*slots >= total) heavy.push_back(j);
            if (heavy.size() < trial.size()) {
                trial.swap(heavy);
                std::sort(trial.begin(), trial.end(), heavier);
            }
            if (c.size() > 150 && trial.size() > 8 && dualBound(holes, w, c, postings, slots)) {
                ++terminal;
                return false;
            }
        }

        // Partition by the first selected trial member. Decrement loads
        // and areas only on newly covered cells. Retire the current and
        // earlier trial members by zeroing them before the child's filter.
        // If all were retired, pass the empty pool for the same early exit.
        std::vector<int> removed;
        ++branch;
        for (int j : trial) {
            removed.push_back(j);
            Holes next = holes;
            std::vector<Choice> pool(c);
            for (int u : p.boxes[c[j].id].cells) if (holes[u]) {
                next[u] = false;
                for (int k : postings[u]) {
                    pool[k].weight -= w[u];
                    --pool[k].area;
                }
            }
            if (removed.size() == pool.size()) pool.clear();
            else for (int k : removed) pool[k] = Choice{};
            if (visit(next, w, std::move(pool), slots-1, total-c[j].weight, area-c[j].area)) {
                witness.push_back(c[j].id);
                return true;
            }
        }
        return false;
    }
};

#endif

int main(int argc, char **argv) {
    try {
        check(argc == 2, "Usage: marked board < input");
        Plane board(argv[1]);
        std::vector<int> ordinary;
        for (int i = 0; i < int(board.boxes.size()); ++i)
            if (board.boxes[i].cells.size() < 36) ordinary.push_back(i);
        check(ordinary.size() == 25067 && std::is_sorted(ordinary.begin(), ordinary.end(),
              [&](int a, int b) { return board.boxes[a].axes < board.boxes[b].axes; }),
              "Ordinary rectangles are not in canonical order");
        int slots = number(std::cin, 1, 12, "Invalid slot count");
        Holes holes{};
        for (int r = 0; r < 21; ++r) {
            unsigned mask = number(std::cin, 0, (1<<21)-1, "Invalid residual row");
            check(!(mask & ~board.rows[r]), "Residual lies off the board");
            for (unsigned u = mask; u; u &= u-1)
                holes[board.index[r][std::countr_zero(u)]] = true;
        }
        Weight weights{}, alt{};
        for (int i = 0; i < 336; ++i) {
            weights[i] = number(std::cin, 0, 1000000, "Invalid root weight");
            check(holes[i] || weights[i] == 0, "Root weight outside residual");
        }
        Wide total = std::accumulate(weights.begin(), weights.end(), Wide(0));
        check(total > 0, "Empty root weight");
        std::vector<Wide> loads;
        for (int id : ordinary) {
            Wide load = 0;
            for (int cell : board.boxes[id].cells) load += weights[cell];
            loads.push_back(load);
        }
        do {
            for (int &x : alt) x = number(std::cin, 0, 1000000, "Invalid replacement weight");
            int e = number(std::cin, 0, int(ordinary.size())-1, "Invalid mark");
            check(slots*loads[e] >= total, "Ineligible mark");
            auto next = holes;
            for (int cell : board.boxes[ordinary[e]].cells) next[cell] = false;
            for (int i = 0; i < 336; ++i)
                check(next[i] || !alt[i], "Replacement weight outside marked residual");

            // In the ORIGINAL weights, companions are no heavier than
            // the mark. A chosen companion and slots-2 others must still
            // supply all the weight outside that mark.
            const Wide floor = total - loads[e] - (slots-2)*loads[e];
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

#ifdef REFERENCE
            Engine engine(board, true);
#else
            Engine engine(board);
#endif
            bool covered = engine.solve(next, alt, pool, slots-1);
            std::cout << (covered ? "COVER" : "EXCLUDED") << ' ' << e << ' '
                      << loads[e] << ' ' << pool.size() << ' ' << engine.nodes << ' '
                      << engine.terminal << ' ' << engine.emptyCell << ' ' << engine.branch;
            if (covered) {
                auto remainder = next;
                check(int(engine.witness.size()) <= slots-1, "Residual cover exceeds budget");
                for (int i : engine.witness) {
                    check(std::binary_search(pool.begin(), pool.end(), i), "Witness left the allowed pool");
                    for (int u : board.boxes[i].cells) remainder[u] = false;
                    std::cout << ' ' << board.boxes[i].axes[0] << ' ' << board.boxes[i].axes[1];
                }
                check(std::none_of(remainder.begin(), remainder.end(), [](bool v) { return v; }),
                      "Witness left a cell uncovered");
            }
            std::cout << std::endl;
            std::cin >> std::ws;
            check(!std::cin.bad(), "Input stream failure");
        } while (!std::cin.eof());
    } catch (const std::exception &err) {
        std::cerr << err.what() << '\n';
        return 1;
    }
    return 0;
}
