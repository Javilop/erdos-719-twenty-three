# Formal reduction to bounded graph tests

[The formal statements](formal/Bridge.lean) include the global packing condition, the local condition and the cover bound in all ranks covered by the paper. These are implications. In particular `with_twenty_three` assumes `Inputs23` and the packing bound. It does not assert Erdős #719 without restrictions.

## Reading the proof

The names below are in `Sauer.Links`.

- [PrivateGraph.direct_many](formal/Outgoing.lean) takes one side of a maximum cut and one more vertex when possible. A map that picks at most one neighbour suffices. No graph orientation library is needed.
- [Exchange.degree_three](formal/Blocks23.lean) and [Exchange.credit](formal/DirectedRows.lean) use those choices to cover conflicting private replacements. [Exchange.pair_up](formal/DoubleDuty.lean) handles the pairs paid for at their common tip. [Exchange.savings](formal/Receipts.lean) couples the two estimates.
- [FirstFailure.tight](formal/StrictBill.lean) and [FirstFailure.small23](formal/Support23.lean) exclude the two extreme support sizes. The integer comparison is proved directly in Lean.
- [Profile.eleven_points](formal/OrderEleven.lean) handles the five-by-five split. [Profile.twelve_points](formal/OrderTwelve.lean) includes the exceptional cost in Sections 11–12 via [Extra.bonus](formal/LowCharge.lean).
- [Profile.thirteen_points](formal/LowSum.lean) uses an alternative to enumerating the degree lists. The derivation is given below.
- [through_twenty_three](formal/TwentyThree.lean) combines the point bounds and the packing certificates for orders 12–14. [TransferTwentyThree.lean](formal/TransferTwentyThree.lean) applies the ordered link argument.

## Exactly what is external

[Inputs23](formal/TwentyThree.lean) extends [Inputs21](formal/Short21.lean). The inherited inputs are `NineCheck`, `LinkGraphCheck`, `CutGraphCheck`, `DeletionCheck`, `TenDeletionCheck`, `GraphEightNine` and `ShadowTwelve`. See the [earlier formal reduction](https://github.com/Javilop/erdos-719-twenty-one/tree/dcefb839b33b163effcc9dcff3b4b9c95b03f050) for their provenance. The five further hypotheses concern finite graphs. The Lean definitions use a fixed carrier of 14 labels and the tests ignore isolated labels outside the specified support.

| Input | Finite content | Source |
|---|---|---|
| [Weights](formal/Profile23.lean) | The lower bounds in Section 9, including the minimum order and the two inherited entries for order twelve | [Graph checker](ci/graphs.py) and the [earlier deletion test](https://github.com/Javilop/erdos-719-fourteen-vertices/tree/b7072efdcd9248149d115a23e9cab6c6e18857bc) |
| [CutBounds](formal/Profile23.lean) | Edge minima for the seven cut thresholds of Section 10 | [Cut checker](ci/cuts.py) |
| [Splits](formal/FivePlusFive.lean) | The exceptional graphs of orders nine and ten admit the stated split after padding to ten points | [Structural test](src/verify.cpp) |
| [Clusters](formal/TwoFives.lean) | The exceptional graphs of order ten consist of two five-cliques with at most one bridge | [Structural test](src/verify.cpp) |
| [Residual](formal/LowCharge.lean) | The residual shadow table gives the baseline, a missing clique edge or the indicated two sets of vertices | [Residual check](ci/cuts.py) |

The independent programs establish finite inputs to the written proof. Their enumeration, its completeness and the correspondence of their output to the Lean predicates are outside the kernel. A standard-axiom report concerns the implication with the displayed hypotheses.

## A shorter count for thirteen points

Write $e$ for the number of used pairs. Of the 13 vertices let $k$ have degree at most seven and $h$ have degree at least eight. Put $d=\sum_{q\le7}(q-5)$, summing over vertices. The sum of the high degrees is at most $12h$. It is also at most $e+\binom h2$, since only pairs inside the high group can count twice. Thus

$$
2e\le 5k+d+\min\{12h,e+\tbinom h2\},\qquad d\le2k.
$$

Put $W=\sum_u w_{11}(q_u)$ unless $p=12$, in which case use row 12. Summing lower supporting lines of the two rows gives

$$
4W+23k\ge 6e+624+9d \quad(p\ne12),\qquad
4W+17k\ge 10e+312+7d \quad(p=12).
$$

For $p=11$ and $e=56$ one can replace $9d$ by $13d$, since no vertex has degree seven. The [deletion bounds](formal/LowCost23.lean) also give $d\ge k$ for $p=12$ and $e=60$. The [integer comparison](formal/LowLines.lean) splits only on the 14 possible values of $h$. Together with the lower bounds for $e$ this gives $W\ge217$ and, for $p\ge13$, $W\ge239$. The surcharge at the opposite ends costs at most 22 in the latter case. This proves $3|L|\ge217$, hence $|L|\ge73$, without taking the output of [prices.py](ci/prices.py) as a hypothesis.

## Replay

The [workflow](.github/workflows/verify.yml) runs a separate Lean job. In a clean checkout with Lean and Lake 4.33.1 and Bash, run

```bash
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --upstream --axioms ../axioms.txt
python3 -B ../ci/negative-lean.py
lake env leanchecker --fresh -v Audit
```

[Audit.lean](formal/Audit.lean) requests 584 reports. The audit checks every name and allows only `propext`, `Classical.choice` and `Quot.sound`. The control run compiles 46 unchanged statements and then requires an error inside each deliberately altered proof. [upstream.py](ci/upstream.py) checks five definitions and the restricted conclusions against the pinned Formal Conjectures revision. The additional hypotheses appear explicitly in [Bridge.lean](formal/Bridge.lean).
