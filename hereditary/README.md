# A second route to the packing-through-23 statements

Javi Lopez · 30 December 2026 · [Erdős #719, xc4676](https://erdosproblemaday.com/submission/xc4676)

This is a conditional proof of the three conclusions at the end of [Bridge.lean](../formal/Bridge.lean#L141-L163). It also supplies the exact four-set premise $H_{23}$ in [the gap-four argument](https://github.com/Javilop/erdos-719-clique-gap/blob/e8b2d30e7763aead10ecb3c298b97e6950d6a376/GAP-FOUR.md) for [29xp6a](https://erdosproblemaday.com/submission/29xp6a). The original paper, its twelve-input reduction and its certificates remain unchanged. The new proof does not check the individual steps of that original route.

**What can be reused.** The [hereditary argument](https://github.com/Javilop/erdos-719-tight-families/blob/80037b0feeb191137201a16dc5dbcfb46a0f6cba/HEREDITARY-EQUALITY.md) gives the four-set bound through 24 from four local statements. Its [Lean theorem](https://github.com/Javilop/erdos-719-tight-families/blob/80037b0feeb191137201a16dc5dbcfb46a0f6cba/formal/HereditaryDesigns.lean#L29-L39) does not assume the bound through 23. The [small-link argument](https://github.com/Javilop/erdos-719-tight-families/blob/80037b0feeb191137201a16dc5dbcfb46a0f6cba/SMALL-LINKS.md#2-nine-batches-of-pair-graphs) still uses graph tables. In particular its eight T batches are the 55,532,805 graphs of this repository. The 27 December [review of 4zz7qr](https://erdosproblemaday.com/submission/4zz7qr) records a rerun of precisely those batches and states what was assumed. The proposed saving is to use that reading of the small-link implication once. No new graph enumeration is claimed.

## Inputs

| Input | Meaning | Where it enters |
| --- | --- | --- |
| [PointLemma](https://github.com/Javilop/erdos-719-tight-families/blob/80037b0feeb191137201a16dc5dbcfb46a0f6cba/formal/HereditaryUnit.lean#L15-L21) | Point-link alternative | Hereditary equality and the extra unit |
| [Profiles](https://github.com/Javilop/erdos-719-tight-families/blob/80037b0feeb191137201a16dc5dbcfb46a0f6cba/formal/HereditaryProfile.lean#L23-L25) | Local estimates and their ledger for a maximum packing | Hereditary equality |
| [SmallLinks](https://github.com/Javilop/erdos-719-tight-families/blob/80037b0feeb191137201a16dc5dbcfb46a0f6cba/formal/HereditaryEnd.lean#L20-L31) | Conditional lower bounds on small links | Hereditary equality |
| [DeletionInputs](https://github.com/Javilop/erdos-719-twenty-one/blob/9a569d9609c84646ce537f1a032d06695bd6745b/formal/TenDependencies.lean#L1039-L1044) | NineCheck, DeletionCheck, CutGraphCheck, K1Table, FinalSearch | Deletion through ten and the small-support alternative |

The last row packages **five** assumptions, so the expanded audit exposes eight inputs in all. Their evidence is external to this deduction. In particular, the per-class exclusion in [u3qaa6](https://erdosproblemaday.com/submission/u3qaa6) is still required. See the [mathematical specification](https://github.com/Javilop/erdos-719-twenty-one/blob/9a569d9609c84646ce537f1a032d06695bd6745b/FINAL-SEARCH.md). The implication does not settle the unrestricted problem.

## The deductions

1. [Two packing conventions](Across.lean#L16-L45). For sets of size $k+1$, sharing at least $k$ points is equivalent to each set losing at most one point upon intersection. Thus both definitions admit the same packings and give the same maximum, including for the empty family.
2. [Deletion](Across.lean#L47-L63). From the five inputs use `ten_from_search` and `ten_removed`. For a triple family $T$ of packing number at most ten, take the resulting maximum packing $Q$ and a cover of $T\setminus Q$ of size at most $2|Q|$. This covers the remaining neighbours as well. It is the precise [ThroughTen](https://github.com/Javilop/erdos-719-tight-families/blob/80037b0feeb191137201a16dc5dbcfb46a0f6cba/formal/HereditaryTen.lean#L11-L13) used by the hereditary proof.
3. [Four-sets](Across.lean#L65-L92). Apply the hereditary theorem to families on natural numbers. The returned collection only promises that each row contains some label of size three. Filter the collection to labels of that size. All rows remain covered and the price cannot increase. For a general linearly ordered ground set, inject just the finite set of active points into the natural numbers. The packing limit survives relabelling and `paid_transfer` pulls the packing and cover back. The ground set can be infinite.
4. [Gap-four premise](Across.lean#L104-L111). Restrict 24 to 23 and take the minimum over covers. This gives $\tau_3(A)\le3\nu(A)$ for every four-set family of packing number at most 23. It supplies the input used in the written argument, without formalizing the rest of that manuscript.
5. [All ranks and local version](Across.lean#L94-L102). For a four-set family on at most eleven points the second alternative uses `nine_transfer`, `nine_pays_ten` and `on_points`. Together with the packing bound, this gives the precise disjunction needed by `mixed_transfer` and `corollary`. The [result at 24 and restriction to 23](Across.lean#L113-L160) therefore includes the local ordered-link theorem as well as the global packing condition. The general-rank application is a deduction from the existing four-set bound through 24.

## Reproduction

[The assembly script](assemble.py) reads the pinned Git objects and writes a fresh Lean 4.33.1 project. It checks the three conclusions against the original text after dropping the hypothesis lists and folding whitespace. It checks the identity of 102 shared Lean sources, including the definitions of packings, the mixed condition and the problem statement. The proof project uses the earlier twenty-one version of `Bridge.lean`, which has no through-23 theorem. It contains neither `TwentyThree.lean` nor `TransferTwentyThree.lean` nor the `Inputs23` declaration.

The 19 hereditary modules come from their original Lean 4.36.0 project. The only two compatibility edits are in `HereditaryEnd.lean`, where `ite_eq_left hn` and `ite_eq_right hn` become `if_pos hn` and `if_neg hn`. The [project manifest](project.sha256) covers all 125 assembled modules, dependencies manifest, toolchain, Lake configuration, Mathlib import list and dependency fetcher.

From the root of this repository in Bash, with Lean 4.33.1 and Python 3.10+ available, set `TEN` and `FAMILY` to the paths of local clones of [twenty-one](https://github.com/Javilop/erdos-719-twenty-one/tree/9a569d9609c84646ce537f1a032d06695bd6745b) and [tight-families](https://github.com/Javilop/erdos-719-tight-families/tree/80037b0feeb191137201a16dc5dbcfb46a0f6cba) containing the linked revisions. Use a fresh output directory.

```bash
set -euo pipefail
python3 -IBS hereditary/assemble.py "$TEN" "$FAMILY" check
(cd check && sha256sum --check ../hereditary/project.sha256)
python3 -IBS check/ci/fetch.py
cd check/formal
mapfile -t libs < MathlibModules.txt
lake exe cache get "${libs[@]}"
lake build --wfail
lake env python3 -IBS ../../hereditary/controls.py
lake env leanchecker --fresh -v TransferAudit
```

[TransferAudit](TransferAudit.lean) displays the five individual premises of `DeletionInputs` and the other inputs each time they are needed. The [controls](controls.py) check fourteen axiom reports and require eight altered examples to fail at type checking. They test the residual family, the cover prices, the packing limits and the local support limit. A rejected edit tests the stated proof application, not mathematical optimality. The [public workflow](../.github/workflows/hereditary.yml) also runs a fresh kernel replay.

OpenAI Codex (Astra) prepared the proof, comparison and controls for Javi Lopez. Credits for the underlying arguments are in the linked papers and repositories.
