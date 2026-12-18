// Input: graph6 on twelve vertices, the graph of absent pairs.
// A cut with too few present internal edges rules out this graph.
#ifdef NDEBUG
#error Assertions required
#endif
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
using namespace std;
using B = unsigned long long;
struct Cut {
  B low, high;
  int need;
  unsigned subset;
};
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  assert(argc == 4);
  const int m = stoi(argv[1]), bound = stoi(argv[2]), t = stoi(argv[3]);
  assert(0 <= m && m <= 17 && 6 <= bound && bound <= 7 && 20 <= t && t <= 29);
  array<Cut, 2048> cuts{};
  int count = 0;
  // Complementing a side leaves the partition unchanged.
  for (int h = 0; h <= 12; ++h) {
    for (unsigned side = 0; side < 2048; ++side) {
      int r = popcount(side);
      if (abs(12 - 2*r) != h)
        continue;
      int need = 66 - r*(12-r) + 1 - t;
      if (need > m)
        continue;
      B a = 0, b = 0;
      for (int i = 1, j = 0; i < 12; ++i)
        for (int k = 0; k < i; ++k, ++j)
          if ((((side >> i) ^ (side >> k)) & 1u) == 0)
            (j < 64 ? a : b) |= 1ULL << (j % 64);
      cuts[count++] = {a, b, need, side};
    }
  }
  long long total = 0, exceptions = 0;
  string line;
  while (cin >> line) {
    if (line.size() != 12 || line.front() != 75)
      return 2;
    B low = 0, high = 0;
    array<int, 12> degree{};
    for (int i = 1, j = 0; i < 12; ++i) {
      for (int k = 0; k < i; ++k, ++j) {
        int c = line[1 + j/6] - 63;
        assert(0 <= c && c < 64);
        if (c & (32 >> (j % 6))) {
          (j < 64 ? low : high) |= 1ULL << (j % 64);
          ++degree[i];
          ++degree[k];
        }
      }
    }
    assert(popcount(low) + popcount(high) == m);
    for (int x : degree)
      assert(x <= bound);
    ++total;
    bool ok = false;
    for (int i = 0; i < count; ++i) {
      auto c = cuts[i];
      if (popcount(low & c.low) + popcount(high & c.high) < c.need)
        continue;
      // Recount the present internal edges from the original string.
      int inside = 0;
      for (int y = 1; y < 12; ++y) {
        for (int x = 0; x < y; ++x) {
          if (((c.subset >> x) & 1) != ((c.subset >> y) & 1))
            continue;
          int place = y*(y-1)/2 + x;
          if (!((line[1 + place/6] - 63) & (32 >> (place % 6))))
            ++inside;
        }
      }
      assert(inside < t);
      ok = true;
      break;
    }
    if (!ok) {
      ++exceptions;
      cout << line << '\n';
    }
  }
  assert(total > 0 && cin.eof() && !cin.bad());
  cout << "counts " << m << ' ' << bound << ' ' << t << ' ' << total
       << ' ' << exceptions << endl;
}
