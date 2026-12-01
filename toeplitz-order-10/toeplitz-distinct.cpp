// Reproduce the order-10 counts for OEIS A369831 and A369833.
// Compile with: c++ -std=c++17 -O3 toeplitz-distinct.cpp -o toeplitz-distinct
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

constexpr int order = 10;
constexpr int mask_count = 1 << order;
using FirstRow = std::array<int, order>;

struct Entry {
    int previous_mask;
    int distance;
};

struct Subproblem {
    std::array<Entry, order> entries;
    int size = 0;
};

std::array<Subproblem, mask_count> make_subproblems() {
    std::array<Subproblem, mask_count> states{};
    for (int mask = 1; mask < mask_count; ++mask) {
        int size = 0;
        for (int col = 0; col < order; ++col) {
            if (mask & (1 << col)) ++size;
        }
        auto& state = states[mask];
        for (int col = 0; col < order; ++col) {
            if (mask & (1 << col)) {
                state.entries[state.size++] =
                    {mask ^ (1 << col), std::abs(size - 1 - col)};
            }
        }
    }
    return states;
}

bool verify(const char* sequence, FirstRow row,
            const std::array<Subproblem, mask_count>& states) {
    // dp[mask] counts ways to match the first |mask| rows to these columns,
    // with product weights. Unsigned arithmetic computes residues modulo 2^64.
    std::array<std::uint64_t, mask_count> dp{};
    dp[0] = 1;
    std::vector<std::uint64_t> residues;
    residues.reserve(3628800);
    do {
        for (int mask = 1; mask < mask_count; ++mask) {
            const auto& state = states[mask];
            std::uint64_t value = 0;
            for (int i = 0; i < state.size; ++i) {
                const auto& entry = state.entries[i];
                value += dp[entry.previous_mask] * row[entry.distance];
            }
            dp[mask] = value;
        }
        residues.push_back(dp.back());
    } while (std::next_permutation(row.begin(), row.end()));

    std::sort(residues.begin(), residues.end());
    const bool distinct = std::adjacent_find(residues.begin(), residues.end()) == residues.end();
    std::cout << sequence << " at order 10: " << residues.size()
              << " first rows, all residues distinct: " << std::boolalpha << distinct << '\n';
    // Distinct residues imply distinct integer permanents. A shared residue
    // alone would require a follow-up calculation in full integer arithmetic.
    return residues.size() == 3628800 && distinct;
}

int main() {
    const auto states = make_subproblems();
    const bool integers = verify("A369831", {1,2,3,4,5,6,7,8,9,10}, states);
    const bool primes = verify("A369833", {2,3,5,7,11,13,17,19,23,29}, states);
    return integers && primes ? 0 : 1;
}
