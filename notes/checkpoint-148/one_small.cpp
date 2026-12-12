struct SmallSearch : NearSearch {
    void evaluate() {
        board();
        budget = 11;
        minimum = 0;
        int n;
        if (!(std::cin >> n) || n <= 0)
            throw std::runtime_error("Missing input count");
        for (int k = 0; k < n; ++k) {
            std::array<Mask,42> pre{};
            for (int j = 0; j < 3; ++j) {
                Word rectangle;
                if (!(std::cin >> rectangle) || rectangle >= (Word{1} << 42))
                    throw std::runtime_error("Bad rectangle code");
                for (int i = 0; i < 42; ++i)
                    if ((rectangle >> i) & 1)
                        pre[i] |= Mask(rectangle >> (i < 21 ? 21 : 0)) & ((1<<21)-1);
            }
            int sum[2]{};
            for (int i = 0; i < 42; ++i) {
                if (pre[i] & ~site[i].zeros)
                    throw std::runtime_error("Forbidden cell");
                sum[i/21] += baseline(i, pre[i]);
            }
            // Allow one full triple and at most one unit of reduction for the hole.
            if (std::max(sum[0], sum[1]) > 68)
                continue;
            int tested = 0, viable = 0, profileCount = 0;
            states = 0;
            for (int i = 0; i < 21; ++i)
                for (Mask u = site[i].zeros & ~pre[i]; u; u &= u-1) {
                    int j = 21 + std::countr_zero(u);
                    int rows = sum[0] - baseline(i, pre[i]) + baseline(i, pre[i] | (u & -u));
                    int cols = sum[1] - baseline(j, pre[j]) + baseline(j, pre[j] | (1u<<i));
                    if (std::max(rows, cols) > 67)
                        continue;
                    ++tested;
                    if (checkHole(i, j, pre, false)) {
                        std::cout << "COVER " << k << ' ' << i << ' ' << j-21;
                        answer.each([](int id){ std::cout << ' ' << id; });
                        std::cout << std::endl;
                        throw std::runtime_error("Unexpected completion");
                    }
                    viable += !profiles.empty();
                    profileCount += profiles.size();
                }
            if (tested)
                std::cout << k << ' ' << tested << ' ' << viable << ' ' << profileCount << ' ' << states << '\n';
        }
        std::cout << "CHECKS " << comparisons << ' ' << nonemptyChecks << '\n';
    }

    int baseline(int i, Mask fill) const {
        const auto &l = site[i];
        Mask rest = l.zeros & ~fill;
        return std::popcount(rest) >= 15 ? 4 : int(l.min[compact(rest, l.zeros)]);
    }
};

int main() {
    try {
        static SmallSearch search;
        search.evaluate();
    } catch(const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
