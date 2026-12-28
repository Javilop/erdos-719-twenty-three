// Verify a graph6 stream before accepting a complete finite batch.
// C++20. No graph library or random choices.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Mask = unsigned;
using Code = uint64_t;
using List = array<int, 12>;
Code chooseTable[67][67]{};

void require(bool b, const char* text) {
    if (!b) throw runtime_error(text);
}

struct Graph {
    int n;
    Mask adj[12]{};

    // In a fixed bucket (n, edge count), rank the set of occupied pair
    // positions in colex order. C(66,33) fits in 64 bits.
    Code rank(const List& order) const {
        Code value = 0;
        int t = 0;
        for (int j = 1; j < n; ++j) {
            Mask a = adj[order[j]];
            for (int i = 0; i < j; ++i)
                if (a & (1u << order[i]))
                    value += chooseTable[j*(j-1)/2+i][++t];
        }
        return value;
    }

    bool twins(int a, int b) const {
        return !((adj[a] ^ adj[b]) & ~((1u << a) | (1u << b)));
    }

    // Fix the first k vertices in their chosen order. Sort the rest by
    // an invariant colour. Colour collisions only force more branching.
    Code canon(List order, int k) const {
        array<uint32_t, 12> c{};
        for (int i = 0; i < n; ++i)
            c[order[i]] = i < k ? 32+i : popcount(adj[order[i]]);
        for (int r = 0; r < 3; ++r) {
            auto next = c;
            for (int i = 0; i < n; ++i) {
                uint32_t v = (c[i]+1)*0x9e3779b9u;
                for (Mask a = adj[i]; a; a &= a-1) {
                    uint32_t w = c[countr_zero(a)] + 5;
                    v += (w*w) ^ (w*0x85ebca6bu);
                }
                next[i] = v;
            }
            c = next;
        }
        sort(order.begin()+k, order.begin()+n, [&](int x, int y){return c[x] < c[y];});
        int left = k;
        while (left < n) {
            int right = left+1;
            bool same = true;
            while (right < n && c[order[left]] == c[order[right]]) {
                same &= twins(order[left], order[right]);
                ++right;
            }
            if (!same) {
                Code best = UINT64_MAX;
                for (int i = left; i < right; ++i) {
                    List branch = order;
                    swap(branch[k], branch[i]);
                    best = min(best, canon(branch, k+1));
                }
                return best;
            }
            left = right;
        }
        return rank(order);
    }
};

int filterBatch(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    require(argc >= 6, "arguments");
    int n = stoi(argv[1]), lo = stoi(argv[2]), hi = stoi(argv[3]);
    int first = stoi(argv[4]), last = first + argc - 6;
    require(5 <= n && n <= 12 && 0 <= lo && lo <= hi && hi < n &&
            0 <= first && first <= last && last <= n*(n-1)/2, "range");
    for (int i = 0; i <= 66; ++i) {
        chooseTable[i][0] = 1;
        for (int j = 1; j <= i; ++j)
            chooseTable[i][j] = chooseTable[i-1][j-1] + chooseTable[i-1][j];
    }
    List order{};
    for (int i = 0; i < n; ++i) order[i] = i;
    vector<Code> seen[67];
    size_t expected[67]{};
    for (int m = first; m <= last; ++m) {
        expected[m] = stoull(argv[m-first+5]);
        seen[m].reserve(expected[m]);
    }
    string line;
    while (getline(cin, line)) {
        require(line.size() == size_t(1+(n*(n-1)+11)/12) && line[0] == n+63, "record");
        Graph g{n};
        int m = 0, bit = 0;
        for (int j = 1; j < n; ++j) {
            for (int i = 0; i < j; ++i, ++bit) {
                int w = line[1+bit/6] - 63;
                require(0 <= w && w <= 63, "graph6 character");
                if (w & (32 >> (bit%6))) {
                    g.adj[i] |= 1u << j;
                    g.adj[j] |= 1u << i;
                    ++m;
                }
            }
        }
        if (bit%6)
            require(!((line.back()-63) & ((1 << (6-bit%6))-1)), "padding");
        for (int i = 0; i < n; ++i) {
            int d = popcount(g.adj[i]);
            require(lo <= d && d <= hi, "degree");
        }
        require(first <= m && m <= last && seen[m].size() < expected[m], "edge bucket");
        seen[m].push_back(g.canon(order, 0));
        cout << line << '\n';
    }
    require(cin.eof() && !cin.bad() && cout.flush(), "stream failure");
    for (int m = first; m <= last; ++m) {
        auto& v = seen[m];
        require(v.size() == expected[m], "missing records");
        sort(v.begin(), v.end());
        require(adjacent_find(v.begin(), v.end()) == v.end(), "isomorphic records");
    }
    return 0;
}

int main(int argc, char** argv) {
    try {
        return filterBatch(argc, argv);
    } catch (const exception& e) {
        cerr << "Orbit filter failed: " << e.what() << '\n';
        return 1;
    }
}
