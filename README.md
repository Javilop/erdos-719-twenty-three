# Conflicts of private replacements and twenty-three four-sets

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean and finite inputs](LEAN.md) · [Reproduction scripts](ci) · [Certificate checks](src) · [GitHub Actions](https://github.com/Javilop/erdos-719-twenty-three/actions/workflows/verify.yml)

**30 December 2026.** The [alternative Lean proof](hereditary/README.md) derives the three packing-through-23 statements and the four-set premise of the gap-four argument from the hereditary route. It keeps the local hypotheses and deletion inputs explicit. [Rebuild and statement checks](https://github.com/Javilop/erdos-719-twenty-three/actions/workflows/hereditary.yml).

For a family of four-element sets, take as many members as possible without repeating a triple. If this gives $m\le23$ members, at most $3m$ triples suffice to cover the whole family. There is no bound on the number of points.

This extends the [packing bound of 21](https://github.com/Javilop/erdos-719-twenty-one/blob/dcefb839b33b163effcc9dcff3b4b9c95b03f050/paper.pdf). A collision can be used to cover two link arrivals at once. After a matching removes those collisions, the other relevant conflicts have degree at most three. Sections 4–6 show how to choose simultaneous replacements using a pseudoforest. The final counting argument uses both endpoints of a pair.

## Scope

- For uniformity $k\ge4$ with the same packing limit, the theorem gives $\tau\le(k-1)\nu$, counting covers and packings by faces of size $k-1$. This attains the [Aharoni–Zerbib conjectured factor](https://arxiv.org/abs/1611.07497) at $k=4$. For larger $k$ it gives a weaker factor.
- This is a partial result on [Erdős Problem 719](https://www.erdosproblems.com/719). Section 14 gives the local condition after grouping simplices by their ordered prefixes. At rank three, each component of tetrahedra joined by a common triangle must have packing number at most 23. Different components can have arbitrarily large total packing number.

## How to check graph coverage

The [review guide](REVIEW-xc4676.md) maps the ten graph hypotheses to finite checks, including two earlier batches at order twelve. The two triple hypotheses remain separate. The public workflow now compares the generated streams with an independent orbit count and rejects isomorphic duplicates. These computations are outside Lean. The Lean statements and the paper are unchanged.

## Verification

The mathematical argument is in the article. Its finite checks use C++20, Python 3.10+ and the graph generator `geng` from [nauty](https://pallini.di.uniroma1.it/). The [dependency notes](THIRD-PARTY-NOTICES.md) give the sources for the earlier results.

```sh
python3 -B ci/graphs.py
python3 -B ci/cuts.py
python3 -B ci/prices.py
```

- [Graph bounds](graphs.txt) cover 55,532,805 isomorphism classes. Matching and cover witnesses are checked on the original input. The structural column counts the four graphs dealt with by partition tests. The 24 altered witnesses and one truncated input must be rejected.
- [Cut bounds](cuts.txt) cover 10,669,386 graphs of absent pairs. Each cut witness is recounted from the original graph. The Python check examines every retained graph, including the three low degree sums.
- [Integer comparisons](prices.txt) give the support and order-thirteen counts.

Set `GENG` to an explicit executable path if needed. The scripts also look for `nauty-geng` and `geng`. Set `CXX` and `CXXFLAGS` for the compiler and flags. Assertions are required. The graph and cut scripts accept `--workers 1` for sequential checks.

## Lean 4

[Lean guide](LEAN.md) · [Exact statements](formal/Bridge.lean) · [Finite assumptions](formal/TwentyThree.lean)

Lean proves the deduction from twelve explicit finite tests, including seven carried over from the previous paper. The graph and SAT computations are external. The proof checks the numerical comparisons in Sections 7 and 12 directly in Lean, using a shorter argument for the second one.

## Attribution and licensing

Javi Lopez directed the work and used OpenAI Codex extensively in the research, proof development, coding, testing and writing. Original code is [MIT](LICENSE). The copied definitions from Formal Conjectures are [Apache 2.0](formal/LICENSE-Formal-Conjectures.txt). The article and original supporting data are [CC BY 4.0](LICENSE-DATA).
