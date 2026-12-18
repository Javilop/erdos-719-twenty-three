// Independent check of a witness on the original graph6 line.
// No search, mutation of the graph or vertex-cover oracle is used here.
#pragma once
#include <array>
#include <bit>
#include <string>
namespace certificate {
using Matching = std::array<unsigned, 6>; // vertex masks for at most six edges
struct Proof {
  Matching first{}, second{};
  int h = 0, j = 0;
  unsigned firstCover = 0, secondCover = 0;
};
inline unsigned edge(int x, int y) { return (1u << x) | (1u << y); }
inline bool legal(const Matching &m, int size, unsigned universe,
                  unsigned &vertices) {
  if (size < 0 || size > 6)
    return false;
  vertices = 0;
  for (int i = 0; i < size; i++) {
    if (std::popcount(m[i]) != 2 || (m[i] & ~universe) || (m[i] & vertices))
      return false;
    vertices |= m[i];
  }
  return true;
}
inline bool among(unsigned x, const Matching &m, int size) {
  for (int i = 0; i < size; i++)
    if (m[i] == x)
      return true;
  return false;
}
// Rows for k=2,3,4,5 and no deletion, columns q=5,...,12.
// At q=12 the two 21s are from Lemma 4 of the fourteen-point paper.
constexpr int bounds[][8] = {
    {10, 14, 16, 18, 19, 20, 23, 21},
    { 8, 12, 14, 16, 18, 19, 22, 21},
    { 8, 11, 12, 15, 17, 19, 21, 17},
    { 8, 11, 12, 13, 14, 16, 20, 17},
    { 8, 11, 12, 13, 14, 15, 16, 17},
};
constexpr int last[] = {9, 13, 15, 17, 19, 21, 22, 16};
inline int demand(int q, int m, int md) {
  if (q < 5 || q > 12 || md < 2 || m > last[q - 5])
    return -1;
  if (m < bounds[4][q - 5])
    return 0;
  for (int k = 5; k >= 2; --k)
    if (m < bounds[k - 2][q - 5])
      return k;
  if ((q == 9 && m == 19) || (q == 10 && m <= 21))
    return 2; // extra structural tests
  return -1;
}
inline bool verify(const std::string &line, const Proof &p, int expectedOrder,
                   int expectedDegree, int upper) {
  int q = expectedOrder;
  if (q < 5 || q > 12 || line.size() != 1 + (q * (q - 1) + 11u) / 12u ||
      line.front() != 63 + q)
    return false;
  unsigned full = (1u << q) - 1, u, v;
  if (!legal(p.first, p.h, full, u) || !legal(p.second, p.j, full, v) ||
      p.j < 1)
    return false;
  if (((p.firstCover | p.secondCover) & ~full) ||
      std::popcount(p.firstCover) > p.h + 2 ||
      std::popcount(p.secondCover) > p.j)
    return false;
  int found1 = 0, found2 = 0, e = 0;
  std::array<int, 12> degree{};
  for (int y = 1; y < q; y++) {
    for (int x = 0; x < y; x++) {
      int index = y * (y - 1) / 2 + x;
      int b = line[1 + index / 6] - 63;
      if (b < 0 || b > 63)
        return false;
      if (!(b & (32 >> (index % 6))))
        continue;
      ++e;
      ++degree[x];
      ++degree[y];
      unsigned a = edge(x, y);
      if (among(a, p.first, p.h)) {
        found1++;
        continue;
      }
      // Every remaining edge meets the first matching and its cover.
      if (p.h && (!(a & u) || !(a & p.firstCover)))
        return false;
      if (among(a, p.second, p.j)) {
        found2++;
        continue;
      }
      if ((a & v) && !(a & p.secondCover))
        return false;
    }
  }
  if (found1 != p.h || found2 != p.j || e > upper)
    return false;
  int md = q;
  for (int i = 0; i < q; i++)
    if (md > degree[i])
      md = degree[i];
  if (md < expectedDegree)
    return false;
  int a = demand(q, e, md);
  if (a < 0)
    return false;
  if (!p.h)
    return true;
  return a > 0 && p.h >= a - 1 && p.j >= a;
}
} // namespace certificate
