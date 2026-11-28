// Exhaust all sizes of the set of maximum rectangles, reusing the quartet orbit index.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main checkpoint140_anchors_command
#include "../checkpoint-140/anchors.cpp"
#undef main
#pragma GCC diagnostic pop
#include <map>

namespace {
using Mask = std::array<Word, 6>;
using Labels = std::vector<int>;

struct Weight {
    std::array<int, 336> cell{};
    std::array<int, 168> load{};
    int cap = 0;
    int total = 0;

    int mass(const Mask &cells) const {
        int sum = 0;
        for (int j = 0; j < 6; ++j)
            for (Word bits = cells[j]; bits; bits &= bits - 1)
                sum += cell[64 * j + std::countr_zero(bits)];
        return sum;
    }
};

struct Candidate {
    int gain;
    int label;
    bool operator<(const Candidate &other) const {
        return gain != other.gain ? gain > other.gain : label < other.label;
    }
};

struct Search {
    const Quartets &index;
    std::vector<Weight> weights;
    std::array<Mask, 168> maximum{};
    std::array<int, 13> chosen{};
    std::map<Labels, int> residual;
    int size = 0, root = 0;
    Word nodes = 0, leaves = 0, pending = 0;

    Search(const Geometry &board, const Quartets &index, const char *path) : index(index) {
        int cell = 0;
        for (int r = 0; r < 21; ++r)
            for (int c = 0; c < 21; ++c) {
                if (!(board.rows[r] >> c & 1)) continue;
                for (int h = 0; h < 168; ++h)
                    if ((board.maximum[h][0] >> r & 1) && (board.maximum[h][1] >> c & 1))
                        maximum[h][cell / 64] |= Word{1} << (cell % 64);
                ++cell;
            }
        require(cell == 336 && index.orbits.size() == 235, "Unexpected board or orbit inventory");
        std::ifstream input(path);
        for (const auto &orbit : index.orbits) {
            Four ids;
            for (int &h : ids) input >> h;
            require(ids == orbit.base, "Wrong quartet representative");
            Weight w;
            input >> w.cap;
            for (int &x : w.cell) {
                input >> x;
                require(bool(input) && 0 <= x && x <= 1000000, "Invalid cell weight");
                w.total += x;
            }
            require(0 < w.cap && w.cap <= w.total && w.total > 9LL * w.cap, "Invalid quartet bound");
            for (int h = 0; h < 168; ++h) w.load[h] = w.mass(maximum[h]);
            for (int h : ids) require(w.load[h] == 0, "A marked rectangle has positive weight");
            weights.push_back(w);
        }
        int extra;
        require(!(input >> extra), "Extra weight data");
    }

    bool leastType(int length, int h) const {
        // Every full family has a quartet of least orbit index. It suffices to start there.
        for (int a = 0; a < length; ++a)
            for (int b = a + 1; b < length; ++b)
                for (int c = b + 1; c < length; ++c)
                    if (index.type[index.rank(chosen[a], chosen[b], chosen[c], h)] < root)
                        return false;
        return true;
    }

    template<class F>
    bool eachQuartet(F check) const {
        for (int a = 0; a < size; ++a)
            for (int b = a + 1; b < size; ++b)
                for (int c = b + 1; c < size; ++c)
                    for (int d = c + 1; d < size; ++d) {
                        int rank = index.rank(chosen[a], chosen[b], chosen[c], chosen[d]);
                        if (check(rank)) return true;
                    }
        return false;
    }

    bool anotherWeight() const {
        return eachQuartet([&](int rank) {
            int orbit = index.type[rank];
            const auto &w = weights[orbit];
            int need = w.total - (13 - size) * w.cap;
            const auto &inverse = index.inverse[index.transporter[rank]];
            for (int s : index.orbits[orbit].stabilizer) {
                Mask covered{};
                int upper = 0;
                for (int i = 0; i < size; ++i) {
                    int h = index.group[s][inverse[chosen[i]]];
                    upper += w.load[h];
                    for (int j = 0; j < 6; ++j) covered[j] |= maximum[h][j];
                }
                if (upper < need || w.mass(covered) < need) return true;
            }
            return false;
        });
    }

    Labels canonical() const {
        Labels best;
        eachQuartet([&](int rank) {
            if (index.type[rank] != root) return false;
            const auto &inverse = index.inverse[index.transporter[rank]];
            for (int s : index.orbits[root].stabilizer) {
                Labels labels;
                for (int i = 0; i < size; ++i)
                    labels.push_back(index.group[s][inverse[chosen[i]]]);
                std::sort(labels.begin(), labels.end());
                if (best.empty() || labels < best) best = labels;
            }
            return false;
        });
        require(!best.empty(), "Missing base for residual");
        return best;
    }

    void branch(const std::vector<Candidate> &options, const Mask &uncovered, int left, int need) {
        ++nodes;
        int length = size - left;
        const auto &w = weights[root];
        // A subset is assigned to its first member in the current gain order.
        for (int i = 0; i + left <= int(options.size()); ++i) {
            int upper = 0;
            for (int j = 0; j < left; ++j) upper += options[i + j].gain;
            if (upper < need) break;
            int h = options[i].label;
            if (!leastType(length, h)) continue;
            chosen[length] = h;
            if (left == 1) {
                ++leaves;
                if (!anotherWeight()) {
                    ++residual[canonical()];
                    ++pending;
                }
                continue;
            }
            Mask remaining;
            for (int j = 0; j < 6; ++j) remaining[j] = uncovered[j] & ~maximum[h][j];
            std::vector<Candidate> next;
            for (int k = i + 1; k < int(options.size()); ++k) {
                int u = options[k].label;
                Mask overlap;
                for (int j = 0; j < 6; ++j)
                    overlap[j] = uncovered[j] & maximum[h][j] & maximum[u][j];
                next.push_back({options[k].gain - w.mass(overlap), u});
            }
            std::sort(next.begin(), next.end());
            branch(next, remaining, left - 1, need - options[i].gain);
        }
    }

    void run(int n) {
        size = n;
        residual.clear();
        for (root = 0; root < int(weights.size()); ++root) {
            nodes = leaves = pending = 0;
            auto &base = index.orbits[root].base;
            std::copy(base.begin(), base.end(), chosen.begin());
            if (n > 4) {
                std::vector<Candidate> options;
                for (int h = 0; h < 168; ++h)
                    if (std::find(base.begin(), base.end(), h) == base.end())
                        options.push_back({weights[root].load[h], h});
                std::sort(options.begin(), options.end());
                Mask all;
                all.fill(~Word{0});
                branch(options, all, n - 4, weights[root].total - (13 - n) * weights[root].cap);
            }
            std::cout << "ROOT " << n << ' ' << root << ' ' << nodes << ' ' << leaves << ' ' << pending << '\n';
        }
        for (auto &[labels, count] : residual) {
            std::cout << "RESIDUAL " << n << ' ' << count;
            for (int h : labels) std::cout << ' ' << h;
            std::cout << '\n';
        }
        std::cout.flush();
    }
};
}

int main(int argc, char **argv) {
    try {
        require(argc == 3, "Usage: weight_search board weights");
        Geometry board(argv[1]);
        Quartets index(board);
        Search search(board, index, argv[2]);
        for (int n = 4; n <= 13; ++n) search.run(n);
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
