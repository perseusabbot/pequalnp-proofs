// Enumerate conflict graph colorings leaving at most two zero cells uncovered.
// Adapted from notes/checkpoint-133/repair.cpp.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <set>
#include <iostream>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
struct Cell { int row, col; Mask rectangles; };

struct Coloring {
    int limit;
    std::vector<std::vector<int>> adjacent;
    std::vector<int> color;
    std::vector<Mask> forbidden;
    std::vector<std::array<unsigned, 14>> counts;
    std::function<void(const std::vector<int>&)> witness;
    std::uint64_t nodes = 0;

    void assign(int remaining, int used, int may_skip) {
        if (!remaining) { witness(color); return; }
        ++nodes;
        int vertex = -1;
        std::pair<int, int> best{-1, -1};
        for (int v = 0; v < int(color.size()); ++v) {
            if (color[v] >= 0) continue;
            std::pair<int, int> score{std::popcount(forbidden[v]), int(adjacent[v].size())};
            if (!may_skip && score.first == limit) return;
            if (score > best) { vertex = v; best = score; }
        }
        // Permuting the unused color names changes no constraint.
        for (int c = 0; c < std::min(used + 1, limit); ++c) {
            Mask bit = Mask{1} << c;
            if (forbidden[vertex] & bit) continue;
            color[vertex] = c;
            for (int w : adjacent[vertex]) {
                if (!counts[w][c]++) forbidden[w] |= bit;
            }
            assign(remaining-1, std::max(used, c+1), may_skip);
            for (int w : adjacent[vertex]) {
                if (!--counts[w][c]) forbidden[w] ^= bit;
            }
            color[vertex] = -1;
        }
        // A skipped vertex consumes one of the two permitted omissions.
        if (may_skip) {
            color[vertex] = limit;
            assign(remaining-1, used, may_skip-1);
            color[vertex] = -1;
        }
    }
};

int main() {
    int n, k, removedCount;
    if (!(std::cin >> n >> k >> removedCount) || n != 21 || k != 14 ||
        removedCount < 1 || removedCount > k) return 1;
    std::vector<Mask> rows(n);
    for (auto &row : rows) if (!(std::cin >> row)) return 1;
    std::vector<std::pair<Mask, Mask>> incumbent(k);
    for (auto &[a,b] : incumbent) if (!(std::cin >> a >> b)) return 1;
    const Mask full = (1u << k) - 1;
    std::vector<Cell> board;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            Mask owners = 0;
            for (int t = 0; t < k; ++t)
                if ((incumbent[t].first >> i) & (incumbent[t].second >> j) & 1u)
                    owners |= 1u << t;
            if ((rows[i] >> j) & 1u) board.push_back({i,j,owners});
            else if (owners) return 1;
        }

    std::uint64_t total = 0, largest = 0;
    unsigned windows = 0;
    for (Mask removed = 0; removed <= full; ++removed) {
        if (std::popcount(removed) != removedCount) continue;
        std::vector<Cell> need;
        for (auto cell : board)
            if (!(cell.rectangles & (full ^ removed))) need.push_back(cell);
        const int m = need.size();
        Coloring solver{removedCount, std::vector<std::vector<int>>(m),
            std::vector<int>(m,-1), std::vector<Mask>(m), std::vector<std::array<unsigned,14>>(m), {}};
        for (int v = 0; v < m; ++v)
            for (int w = 0; w < v; ++w) {
                // Two zeros fit in one rectangle exactly when both crossed entries are zero.
                if ((rows[need[v].row] >> need[w].col) & (rows[need[w].row] >> need[v].col) & 1u) continue;
                solver.adjacent[v].push_back(w);
                solver.adjacent[w].push_back(v);
            }
        std::set<std::vector<std::pair<Mask,Mask>>> hulls;
        solver.witness = [&](const std::vector<int>& colors) {
            std::vector<std::pair<Mask,Mask>> replacement(removedCount);
            for (int v = 0; v < m; ++v) {
                if (colors[v] == removedCount) continue;
                auto &[a,b] = replacement[colors[v]];
                a |= 1u << need[v].row;
                b |= 1u << need[v].col;
            }
            std::vector<int> holes;
            for (auto cell : need) {
                bool covered = false;
                for (auto [a,b] : replacement)
                    if ((a >> cell.row) & (b >> cell.col) & 1u) covered = true;
                if (!covered) holes.push_back(21*cell.row + cell.col);
            }
            std::sort(replacement.begin(), replacement.end());
            if (!hulls.insert(replacement).second) return;
            std::cout << "WITNESS " << removed << ' ' << holes.size();
            for (int h : holes) std::cout << ' ' << h;
            for (auto [a,b] : replacement) std::cout << ' ' << a << ' ' << b;
            std::cout << '\n';
        };
        solver.assign(m,0,2);
        ++windows;
        total += solver.nodes;
        largest = std::max(largest, solver.nodes);
    }
    std::cout << "TOTAL " << removedCount << ' ' << windows << ' ' << total << ' ' << largest << '\n';
}
