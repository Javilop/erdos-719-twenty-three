import TenDependencies
import HereditaryEquality
import HereditaryDesigns

/-!
The four local hypotheses from the hereditary argument are sufficient for the
packing-through-23 statements. The deletion hypothesis follows from the five
separate premises of the ten-row reduction. All hypotheses stay explicit.
-/

set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links.HereditaryTransfer

/-- On uniform families the two packing predicates coincide. -/
theorem packing_iff {k : ℕ} {F : Family ℕ} (u : Uniform (k+1) F) :
    Packed F ↔ TightFamilies.Packing k F := by
  constructor
  · intro p x hx y hy ne
    have e := card_sdiff_add_card_inter x y
    have f := card_sdiff_add_card_inter y x
    rw [inter_comm y x] at f
    have a := u x hx
    have b := u y hy
    by_contra! h
    exact ne (p x hx y hy ⟨by omega, by omega⟩)
  · intro p x hx y hy h
    by_contra ne
    have e := card_sdiff_add_card_inter x y
    have a := u x hx
    have b := p x hx y hy ne
    have c := h.1
    omega

theorem same_number {k : ℕ} {F : Family ℕ} (u : Uniform (k+1) F) :
    nup F = TightFamilies.nu k F := by
  apply le_antisymm
  · obtain ⟨M,m⟩ := pack_exists F
    rw [max_nup m]
    exact TightFamilies.le_nu m.1
      ((packing_iff (k := k) (fun _ x => u _ (m.1 x))).mp m.2.1)
  · obtain ⟨M,m,p,e⟩ := TightFamilies.attains k F
    rw [← e]
    exact nup_ge m ((packing_iff (k := k) (fun _ x => u _ (m x))).mpr p)

/-- Theorem 1 of the ten-row paper gives the exact maximum and residual
cover demanded by the hereditary argument, without an extra hypothesis. -/
theorem deletion (d : Ten.DeletionInputs) : TightFamilies.ThroughTen := by
  intro T u lim
  have sz : Uniform (2+1) T := u
  have eq := same_number sz
  have l : Limited 10 T := nup_bound.mpr (eq.le.trans lim)
  have check := Ten.ten_from_search d.nine d.del d.cut d.k1 d.search
  obtain ⟨Q,h,c⟩ := ten_removed d.nine check T sz l
  obtain ⟨C,szC,cov,b⟩ := tau_witness (F := T \ Q) (r := 2)
    (fun _ x => sz _ (mem_sdiff.mp x).1)
  refine ⟨Q,h.1,(packing_iff (k := 2) (fun _ x => sz _ (h.1 x))).mp h.2.1,
    (max_nup h).symm.trans eq, C, ?_, ?_⟩
  · exact (b.trans c).trans (by rw [max_nup h])
  · intro U x
    obtain ⟨t,a,r⟩ := cov U x
    exact ⟨t,a,szC t a,r⟩

/-- The cover in the hereditary theorem may contain unused labels of
other sizes. Keep just the triples before invoking the transport lemma. -/
theorem natural_four (P : TightFamilies.PointLemma) (TD : TightFamilies.ThroughTen)
    (B : TightFamilies.Profiles) (SL : TightFamilies.SmallLinks)
    (F : Family ℕ) (u : Uniform 4 F) (cap : Limited 24 F) : Paid 3 F := by
  have e : nup F = TightFamilies.nu 3 F := same_number (k := 3) u
  have lim : TightFamilies.nu 3 F ≤ 24 := e.ge.trans (nup_bound.mp cap)
  obtain ⟨C,price,hit⟩ := TightFamilies.through_twenty_four P
    (TightFamilies.hereditary_and_extra P TD B SL).1 u lim
  obtain ⟨M,m⟩ := pack_exists F
  refine ⟨M,m.1,m.2.1,C.filter (fun t => t.card = 3),
    fun _ i => (mem_filter.mp i).2, ?_, ?_⟩
  · intro U h
    obtain ⟨t,a,b,c⟩ := hit U h
    exact ⟨t,mem_filter.mpr ⟨a,b⟩,c⟩
  · exact ((card_filter_le _ _).trans price).trans (by rw [← e,max_nup m])

variable {α : Type*} [LinearOrder α]

/-- A natural-number labelling only has to be injective on active points. -/
theorem any_four (P : TightFamilies.PointLemma) (TD : TightFamilies.ThroughTen)
    (B : TightFamilies.Profiles) (SL : TightFamilies.SmallLinks)
    (F : Family α) (u : Uniform 4 F) (cap : Limited 24 F) : Paid 3 F := by
  obtain ⟨f,g⟩ := assign (H := F) (q := (pts F).card + 1) (by omega) (by omega)
  have inj : Good (fun x => (f x).val) (pts F) :=
    fun _ hx _ hy e => g hx hy (Fin.ext e)
  exact paid_transfer inj (natural_four P TD B SL _ (inj.uniform inside_pts u)
    (on_renamed inj cap))

/-- The extra alternative in the ordered-link condition needs only the
ordinary through-nine theorem, already a field of DeletionInputs. -/
theorem four_local (P : TightFamilies.PointLemma) (d : Ten.DeletionInputs)
    (B : TightFamilies.Profiles) (SL : TightFamilies.SmallLinks)
    (F : Family α) (u : Uniform 4 F) (cap : Limited 24 F ∨ (pts F).card ≤ 11) :
    Paid 3 F := by
  rcases cap with h|h
  · exact any_four P (deletion d) B SL F u h
  · exact on_points (nine_pays_ten (nine_transfer d.nine)) u h

/-- This is exactly the H23 hypothesis used in the gap-four argument.
It only needs the four local statements of the hereditary reduction. -/
theorem gap_input (P : TightFamilies.PointLemma) (TD : TightFamilies.ThroughTen)
    (B : TightFamilies.Profiles) (SL : TightFamilies.SmallLinks)
    (A : Family α) (u : Uniform 4 A) (lim : Limited 23 A) : tau 3 A ≤ 3 * nup A := by
  obtain ⟨M,sub,pk,C,sz,hit,ct⟩ := any_four P TD B SL A u
    (fun R s p => (lim R s p).trans (by decide))
  exact tau_le ⟨C,sz,hit,ct.trans (Nat.mul_le_mul_left _ (nup_ge sub pk))⟩

theorem cover_at_24 (P : TightFamilies.PointLemma) (d : Ten.DeletionInputs)
    (B : TightFamilies.Profiles) (SL : TightFamilies.SmallLinks) {r : ℕ} (hr : 3 ≤ r)
    (A : Family α) (u : Uniform (r+1) A) (cap : Mixed r 24 11 A) : Paid r A :=
  mixed_transfer (four_local P d B SL) hr u cap

theorem decompose_at_24 (P : TightFamilies.PointLemma) (d : Ten.DeletionInputs)
    (B : TightFamilies.Profiles) (SL : TightFamilies.SmallLinks)
    (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (H : Finset (Finset (Fin n)))
    (cap : Mixed r 24 11 (simplices H r)) (h : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  corollary (four_local P d B SL) hr h cap

theorem lift_limit {F : Family α} (h : Limited 23 F) : Limited 24 F :=
  fun M s p => (h M s p).trans (by decide)

theorem lift_local {r : ℕ} {F : Family α} (h : Mixed r 23 11 F) :
    Mixed r 24 11 F :=
  fun X x A a c => (h X x A a c).imp_left lift_limit

/- The following three telescopes after the inputs match the corresponding
conclusions of the packing-through-23 project. -/
theorem cover_twenty_three (P : TightFamilies.PointLemma) (d : Ten.DeletionInputs)
    (B : TightFamilies.Profiles) (SL : TightFamilies.SmallLinks) :
    ∀ {α : Type*} [LinearOrder α] {r : ℕ}, 3 ≤ r → ∀ A : Family α,
    Uniform (r+1) A → Limited 23 A → Paid r A := by
  intro α inst r hr A u h
  exact cover_at_24 P d B SL hr A u (Mixed.by_packing (lift_limit h))

theorem with_local_twenty_three (P : TightFamilies.PointLemma) (d : Ten.DeletionInputs)
    (B : TightFamilies.Profiles) (SL : TightFamilies.SmallLinks) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), Mixed r 23 11 (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact decompose_at_24 P d B SL r hr n H (lift_local cap) h

theorem with_twenty_three (P : TightFamilies.PointLemma) (d : Ten.DeletionInputs)
    (B : TightFamilies.Profiles) (SL : TightFamilies.SmallLinks) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ M ⊆ simplices H r, Packed M → M.card ≤ 23) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact with_local_twenty_three P d B SL r hr n H (Mixed.by_packing cap) h

end Sauer.Links.HereditaryTransfer
