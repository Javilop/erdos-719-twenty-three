# A review route for the packing bound through twenty-three

[Inputs23](formal/TwentyThree.lean#L11-L17) contains twelve premises. **Ten concern ordinary graphs**. This note gives a single route to them via the graph and cut batches in this repository and just the two order-twelve batches of [Fourteen](https://github.com/Javilop/erdos-719-fourteen-vertices/tree/b7072efdcd9248149d115a23e9cab6c6e18857bc). The replay adds an independent check of completeness. The remaining premises concern triples.

The [article](paper.tex), the three Python batch and arithmetic drivers, and the sources under `src` coincide at [3238a9e](https://github.com/Javilop/erdos-719-twenty-three/tree/3238a9e11fbb95e0701686da79fe67c9bad79853) and [1cdd297](https://github.com/Javilop/erdos-719-twenty-three/tree/1cdd2979f1fab9fd198f8cba680d5607010e5f8e). The latter adds the Lean implication. No hypothesis is silently removed from [through_twenty_three](formal/TwentyThree.lean#L87-L90).

## The five new inputs

### Weights, Splits and Clusters

Let $q$ count active vertices and $g$ count edges. A leaf edge gives a one-edge reduction by choosing the endpoint opposite the leaf. At minimum degree two, three vertices give a triangle admitting a one-edge reduction. On four vertices the complement is a matching, so take a perfect matching of the graph and cover the remaining edges by the endpoints of one matched edge. Thus $q\ge5$ before enumeration. For [Tests and Weights](formal/Profile23.lean#L73-L84), inactive labels may be dropped or adjoined freely. All matchings live on the support. Their incidence conditions and minimum cover costs are unchanged.

**Read a witness against the Lean predicates.** On two-element sets [Touch and Packed](formal/Packing.lean#L10-L54) say respectively that two edges meet and that distinct chosen edges are disjoint. For [near](formal/Minimal.lean#L16-L18), removing the chosen matching leaves precisely its other incident edges. A vertex mask covering them supplies the family of singletons in [tau_le](formal/Numbers.lean#L31-L43). Unused labels play no role. A cover can be restricted to the active vertices without increasing its cost.

In [the witness checker](src/certificate.hpp#L55-L111), let $J,N$ be the first and second matchings, of sizes $h,j$. The masks within each list have two endpoints apiece and are disjoint. The counters certify membership, counting $N$ only after skipping $J$. Thus $N\subseteq G\setminus J$. If $h=0$, the second cover costs at most $j$ and meets every other edge incident to $N$. Since $j>0$, this contradicts [NoLinkReduction](formal/Near.lean#L27-L28).

For $h>0$, let $a$ be the positive demand and take any applicable $k=p-9\le a$. The checks give $h\ge a-1$, $j\ge a$, hence $p\le h+10$. **Every** edge outside $J$ meets both its endpoint union and its first cover of size at most $h+2$. This supplies the cheapness premise of [StableAt](formal/Stable.lean#L37-L39). Any packed extension $K$ of $J$ in $G$ must equal $J$, by that same incidence test. Thus [LinkRigidFrom](formal/Threshold.lean#L14-L15) applies to $G\setminus J$ with threshold $k$. The second cover contradicts it for $N$. This reasoning permits shared vertices between $J$ and $N$, and establishes why a witness at a higher demand suffices for a lower one.

The [five rows in C++](src/certificate.hpp#L33-L54) agree with [the five Lean rows](formal/Profile23.lean#L18-L71). Failure at the bottom row demands an ordinary reduction. Otherwise use the largest $k=2,3,4,5$ whose row $p=k+9$ fails, with two extra tests at $k=2$. The [limits](ci/graphs.py#L13-L19) cover every violation or extra test through order eleven. At order twelve the present run covers only $g\le16$. See below for the two prices 21.

At $q=9,g=19$ and $q=10,g\le21$, [the search](src/verify.cpp#L93-L123) may accept a structural witness [after the other checks](src/verify.cpp#L153-L184). The test requires $g=20,21$ at order ten, so this exception cannot pass a graph below its price. It tries five-element sides excluding label 9, which suffices by complementation.

* At order nine label 9 is isolated. The two vertices in mask $u$ cover every crossing edge because no such edge survives deletion of $u$. This gives [SplitAt](formal/FivePlusFive.lean#L15-L23) for any specified tenth label, by relabelling that isolate.
* At order ten an internal degree sum of 40 is equality in the bound for two classes of size five. Each is complete. There are exactly $g-20$ crossing edges. Take these as $D$ and colour the classes differently to obtain [TwinFive](formal/TwoFives.lean#L15-L24), colouring unused labels arbitrarily. One endpoint of the possible bridge suffices for the split.

The 55,532,805 records include four structural cases, two at each order. The structural column of [graphs.txt](graphs.txt) **overlaps** the attempt columns.

**Small witnesses for checking by hand.** In a local replay, printing the input line as the structural counter increments gave the following representatives, up to relabelling. The two ten-vertex graphs are the disjoint pair of five-cliques and that pair with a single bridge. Both nine-vertex graphs have a five-clique minus one edge $ab$, a disjoint four-clique and exactly one further edge from each vertex of the four-clique to one of $a,b$. The allocations to $a,b$ are $1+3$ and $2+2$. Adjoin the isolate to the four-clique. The ends $a,b$ cover every crossing edge.

### CutBounds and Residual

Write $Q$ for the graph on twelve active vertices. For [Sums and CutBounds](formal/Profile23.lean#L86-L95), extending a side by unused labels does not change [internalEdges](formal/Shadow.lean#L77-L78). Fixing the last active point outside the side gives 2,048 cuts. If a target lower bound $E$ on present pairs failed, retain just $67-E$ absent pairs. This only increases the number of present internal edges on each cut and preserves the lower degree bound. Thus the seven cases for $d=20,21,22,23,25,27,29$ need exactly $17,16,13,11,7,4,2$ absences. Their degree upper bound in the absence graph is seven for the first four cases and six thereafter.

For a side of size $r$, the number of possible internal edges is $66-r(12-r)$. A cut disproves the demand $d$ if at least $66-r(12-r)+1-d$ of these are absent. [cuts.cpp](src/cuts.cpp#L26-L88) precomputes the masks, then recounts each successful cut on the original record. The seven cases have zero survivors.

[Residual](formal/LowCharge.lean#L15-L34) requires exactly 10 or 9 absences at $p=11$, or 6 or 5 at $p=12$. Among these [four batches](cuts.txt), respectively 32, 263, 11 and 26 graphs pass all cuts. [The Python step](ci/cuts.py#L24-L71) rebuilds the present graph, checks every cut by adding one vertex at a time, and sums the prices of the actual degrees. Adding a vertex changes crossing size by its degree less twice its neighbours on the old side. Three sums fall below 232, all at $p=11$.

* In one case a degree-five point has two nonadjacent neighbours. This is the first exception in the Lean disjunction.
* In the other two, for one point $u$ of degree five take its degree-ten neighbours as $V$ and those degree-ten points [outside](formal/LowFive.lean#L81) adjacent to every member of $V$ as $W$. This is precisely `Extra`. The test takes a maximum over **single** choices of $u$. If the base is low, any successful positive extra term therefore witnesses the existential claim with the same $u,V,W$. The reported triples of base and two sizes, $(229,4,2)$ and $(231,2,3)$, both reach 232 by adding the smaller of one less than the first size and twice the second. The transfer to actual link costs is the separate [bonus argument](formal/LowCharge.lean#L38-L57).

For a direct check, label the twelve vertices $0,\ldots,11$ and take $u=11$. These are the three low cases up to relabelling, recovered by summing the Lean rows on the graphs passing the cuts. A pair $(i,j)$ in the third column is absent. Together with the missing edges at $u$ this specifies the entire graph.

| Price | Non-neighbours of $u$ other than $u$ | Other absent pairs | Certificate |
|---|---|---|---|
| 231 | $0,1,3,4,5,6$ | $(0,8),(1,9),(2,10)$ | $2,10$ are nonadjacent neighbours of $u$. |
| 229 | $0,1,2,3,4,5$ | $(0,7),(1,8),(2,9),(3,10)$ | $V=\{7,8,9,10\}$ and $W=\{4,5\}$ |
| 231 | $0,1,4,5,6,10$ | $(0,10),(1,10),(2,10),(3,10)$ | $V=\{2,3\}$ and $W=\{4,5,6\}$ |

## Which earlier inputs still need work?

The four [original fields](formal/Twenty.lean#L13-L18) and the [three added at twenty-one](formal/Short21.lean#L12-L30) need only one further graph run. The following implications use the numerical rows proved by these checks. They avoid any appeal to a later packing theorem.

1. **[DeletionCheck](formal/DeletionTable.lean#L13-L32).** At $q\le11$ the five price rows dominate every applicable floor at $11\le p\le15$ by direct comparison. At $p=10$ stability implies stability at 11 since fewer first matchings qualify and the conclusion only rules out larger second matchings. At $q=12$ the unconditional price 17 suffices for $p\ge13$. For $p\le12$ use the [two order-twelve batches](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/ci/graphs.py#L17-L18) with that repository's [checker](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/src/certificate.hpp#L35-L109). The first covers 38,467,114 graphs of minimum degree two through twenty edges. Below fifteen edges it demands an ordinary reduction. Otherwise demand three covers every $p\le12$. This also supplies both entries 21 of Weights on any carrier. At $p=10$, a vertex of degree two is impossible. Apply StableAt to a singleton incident edge. Deleting its packed extension leaves the other edge as a leaf edge, contradicting rigidity at one. Thus the remaining 21 to 23 edges need only the second batch of 33,454,394 graphs of minimum degree three, with demand one. The argument for the two prices 21 uses only the older check, avoiding a circular appeal to Weights.
2. **[LinkGraphCheck](formal/FiniteGraph.lean#L14-L20).** The bottom row gives $g\ge8$ at five and $g\ge q+5$ at six through eleven. These imply $4(q+1)\le3g$. The extra [Rich](formal/Grow.lean#L13-L15) property implies stability at 11, and row 11 gives $g\ge2q$.
3. **[CutGraphCheck](formal/FiniteGraph.lean#L22-L32).** At twelve vertices the $d=21$ case gives $e\ge51$ present pairs. If at least six vertices have degree eleven, all absences fit into one side of a balanced cut. Hence at most nine pairs are missing and $e\ge57$. With at most five such vertices $194+2\cdot5\le4e$ suffices. At eleven vertices any five missing pairs fit into the sides of a $5+6$ partition. A component using four or more vertices fits in the six and leaves at most two edges. Otherwise place two three-vertex components in the six, or one in the five and at most three pairs in the six. With pairs only, distribute at most five. Such a cut would leave at most twenty internal edges. Thus there are at most four absences, giving $e\ge51$, minimum degree six and no degree-eleven surcharge.
4. **GraphEightNine** follows from row 11 at orders eight and nine, giving $18,19$ against $17,19$ required.
5. **ShadowTwelve** follows from the $d=23,25$ cases of CutBounds, giving $56,60$ against $54,56$ required. The degree of a vertex equals the size of its graph link, by the singleton correspondence.
6. **[NineCheck](formal/Nine.lean#L11-L12)** remains the ordinary pair-cover statement for triples of packing number at most nine.
7. **[TenDeletionCheck](formal/TenRemoval.lean#L11-L16)** remains the existence of a suitable maximum packing whose deletion leaves cost at most twenty under the stated irreducibility and support assumptions. It is not an ordinary cover bound.

## How to reuse the written argument

* [Sections 3–6](paper.tex#L105-L251). The matching of equal arrivals earns one unit per pair in the bill. Its unmatched rows have the separation property that touching replacements add different points. The witness graph argument works on **any** collection with that separation property. For an edge $ij$, privacy and distinct arrivals force reciprocal inclusions and one shared base point $x$. The rows meet in $x$ and their common omitted point. Given $i,x$, these two points and $v_i$ determine a triple in the other row, so packing gives at most one neighbour for that $x$. The larger side of a maximum cut induces a matching and isolates. Adding one vertex creates at most one cycle since its degree is at most three. Orient towards that cycle or a root. For a missed member, replacements prescribed by the selected rows cannot touch because their witness would be covered at the tail. Each previously chosen replacement can forbid at most one remaining private option of a long book. If both shared points are internal to the missed member, the option using the other row's outside point would already violate privacy. Otherwise at most one outside point remains. Including the missed member itself rules out at most four choices. This proves the saving without assuming independence between the two bills. See [the common parameters](formal/Receipts.lean#L115-L134).
* [Sections 8–13](paper.tex#L301-L503). The ordinary graph test needs a reduction-free graph and the specified deletion property. To derive the latter, use the whole-family bound through nine for the untouched triples when the matching fails to extend to a maximum, or after a large reduction in the residue. The respective packing bounds are $p-h-1\le9$ and $p-j\le9$. Maximality of the first matching leaves exactly the edge deletion at that point. On thirteen points the surcharge uses the *same* graph at the other endpoint. The [Lean comparison](formal/LowLines.lean) avoids a degree-list oracle. The separate [price check](ci/prices.py) gives lower bounds $217,222,221,234,236,249,259$ for $p=11$ through 17 and a final margin of just two at support thirteen. The [formal case split](formal/TwentyThree.lean#L19-L39) shows exactly which premises enter the costs 78, 78 and 73.

## A coverage test independent of the graph generator

The replay below feeds the **same records** to the existing checkers through two small companion programs. The graph generator proposes representatives. Each edge count needs both the exact number of classes and a check that distinct records belong to distinct classes.

**Count the classes.** [orbit-count.py](orbit-count.py) uses the orbit-counting lemma. For minimum degree $d$, mark any subset of the cycles of a vertex permutation and require degrees below $d$ on the marked cycles. A fixed graph has constant degree on each cycle, so inclusion-exclusion on cycles removes exactly the unwanted graphs. For the unmarked and marked partitions $\lambda,\mu$ of total size $n$, put $z(\lambda)=\prod_a a^{m_a}m_a!$ with $m_a$ the multiplicity of $a$. The number of permutations with that marking is $n!/(z(\lambda)z(\mu))$. Hence the edge enumerator is

$$
\frac1{n!}\sum_{\lambda,\mu}(-1)^{\ell(\mu)}
\frac{n!}{z(\lambda)z(\mu)}\,F_{\lambda,\mu}(X).
$$

Here $\ell$ counts cycles. To compute $F$, choose entire pair orbits. Within an $a$-cycle each distance below $a/2$ gives one orbit of size $a$, costing degree two. For even $a$ the opposite pairs form one orbit of size $a/2$, costing degree one. Between cycles of lengths $a,b$ there are $\gcd(a,b)$ orbits of size $\operatorname{lcm}(a,b)$. An orbit of size $s$ costs degrees $s/a,s/b$ there. Choosing $t$ of $c$ equivalent orbits has weight $\binom ct X^{st}$. Process all orbits meeting the first marked cycle, starting with degree allowance $d-1$ on each marked cycle. The remaining choices depend only on the lengths and remaining allowances, so these can be sorted for caching. Orbits meeting only unmarked cycles contribute freely. Evaluation at $X=2^{67}$ is exact since only the final coefficients are unpacked and each is at most $2^{66}$. A maximum degree bound on missing pairs becomes a minimum degree bound on the complement, reversing the coefficient list.

**Distinguish the records.** [orbit-filter.cpp](orbit-filter.cpp) checks the order, degree range, individual edge counts and graph6 encoding. For each graph it constructs a deterministic key. Start with an ordered list of fixed vertices, initially empty. Colour them by position and the others by degree. Three rounds combining a colour and a sum over neighbours respect relabelling, including any unsigned arithmetic collisions. Sort the unfixed vertices by colour. Within a colour class the order is immaterial if transposing its first member with any other in the class preserves adjacency, since those transpositions generate all permutations of the class. In the first class failing this test, branch on **every** member as the next fixed vertex and take the minimum recursive key. The class selected is invariant because the transposition test is equivalent to all class permutations preserving adjacency. Each recursion fixes one more vertex.

At a leaf use the resulting order to number pairs from zero in graph6 order. The key is $\sum_{i=1}^{m}\binom{p_i}i$ for the occupied positions $p_1<\cdots<p_m$. This is the colex rank, obtained by first counting the sets with smaller last position, then recurring on the remaining positions. Every key fits in 64 bits since $\binom{66}{33}<2^{64}$. Isomorphic inputs always give the same key. Sorting and rejecting duplicate keys therefore proves pairwise inequivalence. Colour collisions can increase work without invalidating the implication. Together with the counts this proves coverage. The driver requires successful exit from both the stream check and the original witness program. A failed replay invalidates all partial output.

The [Fourteen coverage guide](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/2fff8438b3bfd6431264da0b197e666a1d107c2d/REVIEW-f2baa5.md) shows how the two order-twelve batches supply the missing parts of DeletionCheck. The filter and orbit calculation are identical in the two supplements.

## Replay

From the repository root with Python 3.10+, C++20 and nauty, set `REAL_GENG` to the installed executable. Run one batch at a time to limit memory. The largest batch holds fewer than 53 million 64-bit keys.

~~~sh
set -eu
export REAL_GENG=/usr/bin/nauty-geng
export GENG=./orbit-count.py
export ORBIT_FILTER=./orbit-filter
c++ -O3 -std=c++20 orbit-filter.cpp -o orbit-filter
python3 -B orbit-controls.py
python3 -B ci/graphs.py --workers 1
python3 -B ci/cuts.py --workers 1
python3 -B ci/prices.py
~~~

[Controls](orbit-controls.py) enumerate labelled graphs through order six, group them by adjacent transpositions and compare every positive minimum-degree threshold, edge count by edge count, with the orbit formula. They also check 64 seeded relabellings at orders five through twelve, and reject malformed, incomplete or duplicated streams.

For a control preserving **all** bucket sizes, there are two classes of eight-edge graphs on five vertices, according as the missing edges meet or are disjoint. The first stream below contains both. The second replaces one class by a distinct labelling of the other. The expected error is `isomorphic records`.

~~~sh
set -eu
printf 'DN{\nD]{\n' | ./orbit-filter 5 2 4 8 2 >/dev/null
if printf 'DN{\nD~c\n' | ./orbit-filter 5 2 4 8 2 >/dev/null
then exit 1
fi
~~~

These checks are a computational argument outside Lean. The accompanying code and review notes were prepared with OpenAI Codex. The resulting evidence makes no claim of independent human review.

For the two additional batches set `GENG` and `ORBIT_FILTER` to the **absolute** paths of the same two companion executables. In the Fourteen checkout at `b7072efdcd9248149d115a23e9cab6c6e18857bc` run `python3 -B ci/graphs.py --order 12 --workers 1` and compare the two order-twelve rows with [its record](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/graphs.txt).
