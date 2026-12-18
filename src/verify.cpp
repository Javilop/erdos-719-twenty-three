// Check lower bounds for graphs with deletable matchings.
// Stream graph6 without a header. An empty/truncated stream cannot pass.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>

#include "certificate.hpp"
using namespace std;
certificate::Proof pr;
unsigned chosen;
using B = unsigned;
B bit(int i) { return 1u << i; }
B lowbit(B x) { return x & -x; }
using Graph = array<B, 12>;
bool cover(const Graph &a, B left, int k) {
  // Find an uncovered edge. Every cover contains one of its two ends.
  for (B x = left; x; x -= lowbit(x)) {
    int i = countr_zero(x);
    B z = a[i] & left;
    if (!z)
      continue;
    if (k == 0)
      return false;
    return cover(a, left ^ bit(i), k - 1) || cover(a, left ^ lowbit(z), k - 1);
  }
  chosen = left;
  return true;
}
bool reduce(Graph &a, B free, B used, int h, int n, int target = 1) {
  if (h >= target) {
    Graph r{};
    for (int i = 0; i < n; ++i)
      r[i] = used & bit(i) ? a[i] : a[i] & used;
    if (cover(r, bit(n) - 1, h)) {
      pr.j = h;
      pr.secondCover = (bit(n) - 1) ^ chosen;
      return true;
    }
  }
  while (free) {
    int i = countr_zero(free);
    free -= bit(i);
    for (B z = a[i] & free; z; z -= lowbit(z)) {
      int j = countr_zero(z);
      a[i] ^= bit(j);
      a[j] ^= bit(i);
      pr.second[h] = certificate::edge(i, j);
      bool ok =
          reduce(a, free ^ bit(j), used | bit(i) | bit(j), h + 1, n, target);
      a[i] ^= bit(j);
      a[j] ^= bit(i);
      if (ok)
        return true;
    }
  }
  return false;
}
// At each leaf, 'open' consists of all unmatched points (including skipped
// ones). The same witness at a higher threshold works at all lower ones.
int threshold;
bool challenge(Graph &a, B free, B open, int h, int n) {
  if (!free) {
    for (B z = open; z; z -= lowbit(z))
      if (a[countr_zero(z)] & open)
        return false;
    if (h < threshold - 1 || !cover(a, bit(n) - 1, h + 2))
      return false;
    pr.h = h;
    pr.firstCover = (bit(n) - 1) ^ chosen;
    return reduce(a, bit(n) - 1, 0, 0, n, threshold);
  }
  int i = countr_zero(free);
  free -= bit(i);
  for (B z = a[i] & free; z; z -= lowbit(z)) {
    int j = countr_zero(z);
    a[i] ^= bit(j);
    a[j] ^= bit(i);
    pr.first[h] = certificate::edge(i, j);
    bool ok = challenge(a, free ^ bit(j), open ^ bit(i) ^ bit(j), h + 1, n);
    a[i] ^= bit(j);
    a[j] ^= bit(i);
    if (ok)
      return true;
  }
  return challenge(a, free, open, h, n);
}
// For nine real points plus one isolated point, find a balanced cut
// whose crossing edges can be covered by at most two vertices.
// For ten real points, require two complete classes of five.
bool special(const Graph &a, int n, int m) {
  B full = bit(10) - 1;
  if (!(n == 9 && m == 19) && !(n == 10 && (m == 20 || m == 21)))
    return false;
  for (B x = 1; x < bit(9); ++x) {
    if (popcount(x) != 5)
      continue;
    if (n == 10) {
      int inside = 0;
      for (int i = 0; i < 10; ++i)
        inside += popcount(a[i] & (x & bit(i) ? x : full ^ x));
      if (inside == 40)
        return true;
    } else {
      for (B u = 1; u < bit(10); ++u) {
        if (popcount(u) != 2)
          continue;
        bool good = true;
        for (int i = 0; i < 10; ++i)
          if ((x & ~u & bit(i)) && (a[i] & ~x & ~u))
            good = false;
        if (good)
          return true;
      }
    }
  }
  return false;
}
int main(int argc, char **argv) {
  assert(argc == 4);
  const int n = stoi(argv[1]), delta = stoi(argv[2]), end = stoi(argv[3]);
  assert(5 <= n && n <= 12);
  assert(delta == 2 && end == certificate::last[n-5]);
  int exceptions = 0;
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  long long total = 0;
  array<long long, 6> attempted{};
  string l;
  const B mask = bit(n) - 1;
  while (cin >> l) {
    if (int(l.size()) != 1 + (n * (n - 1) / 2 + 5) / 6 || l[0] - 63 != n) {
      cerr << "Invalid graph6 length or order" << endl;
      return 2;
    }
    Graph g{};
    int p = 0, m = 0;
    for (int i = 1; i < n; i++)
      for (int j = 0; j < i; j++, p++) {
        int w = l[1 + p / 6] - 63;
        assert(0 <= w && w < 64);
        if ((w >> (5 - p % 6)) & 1)
          g[i] |= bit(j), g[j] |= bit(i), m++;
      }
    for (int i = 0; i < n; ++i)
      assert(popcount(g[i]) >= delta);
    assert(m <= end);
    ++total;
    int a = certificate::demand(n, m, delta);
    assert(a >= 0);
    attempted[a]++;
    threshold = a;
    bool found = a > 0 && challenge(g, mask, mask, 0, n);
    if (!found) {
      pr.h = 0;
      pr.firstCover = 0;
      found = reduce(g, mask, 0, 0, n);
    }
    if (found) {
      assert(certificate::verify(l, pr, n, delta, end));
      if (total == 1) {
        auto bad = pr;
        bad.second[0] = 0;
        assert(!certificate::verify(l, bad, n, delta, end));
        bad = pr;
        bad.j = 0;
        assert(!certificate::verify(l, bad, n, delta, end));
        bad = pr;
        bad.secondCover = mask;
        assert(!certificate::verify(l, bad, n, delta, end));
      }
      continue;
    }
    if (a == 2 && special(g, n, m)) {
      ++exceptions;
      continue;
    }
    cerr << "Unresolved " << l << " q " << n << " m " << m << " k " << a
         << endl;
    return 1;
  }
  assert(cin.eof() && !cin.bad() && total);
  cout << n << " " << delta << " " << total;
  for (auto b : attempted)
    cout << " " << b;
  cout << " " << exceptions << endl;
}
