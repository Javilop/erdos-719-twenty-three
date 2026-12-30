import Across

/- Expanded hypotheses and conclusions, including the general-rank endpoints. -/
set_option autoImplicit false
open Finset Sauer.Small
namespace Sauer.Links.HereditaryTransfer
open Ten

variable (P : TightFamilies.PointLemma) (B : TightFamilies.Profiles)
  (SL : TightFamilies.SmallLinks)
  (nine : NineCheck) (del : DeletionCheck) (cut : CutGraphCheck)
  (k1 : K1Table) (search : FinalSearch)

example : ∀ T : Family ℕ, Uniform 3 T → TightFamilies.nu 2 T ≤ 10 →
    ∃ Q ⊆ T, TightFamilies.Packing 2 Q ∧ Q.card = TightFamilies.nu 2 T ∧
      ∃ C : Family ℕ, C.card ≤ 2*Q.card ∧
        ∀ U ∈ T \ Q, ∃ t ∈ C, t.card = 2 ∧ t ⊆ U :=
  deletion ⟨nine,del,cut,k1,search⟩

example {α : Type*} [LinearOrder α] (A : Family α)
    (u : Uniform 4 A) (lim : Limited 23 A) :
    tau 3 A ≤ 3 * nup A :=
  gap_input P (deletion ⟨nine,del,cut,k1,search⟩) B SL A u lim

example {α : Type*} [LinearOrder α] (A : Family α) (h : Uniform 4 A)
    (c : Limited 24 A) : Paid 3 A :=
  any_four P (deletion ⟨nine,del,cut,k1,search⟩) B SL A h c

example : ∀ {α : Type*} [LinearOrder α] {r : ℕ}, 3 ≤ r → ∀ A : Family α,
    Uniform (r+1) A → Limited 23 A → Paid r A :=
  cover_twenty_three P ⟨nine,del,cut,k1,search⟩ B SL

example : ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    Mixed r 23 11 (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  with_local_twenty_three P ⟨nine,del,cut,k1,search⟩ B SL

example : ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∀ M ⊆ simplices H r, Packed M → M.card ≤ 23) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  with_twenty_three P ⟨nine,del,cut,k1,search⟩ B SL

example : ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∀ M ⊆ simplices H r, Packed M → M.card ≤ 24) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H cap h
  exact decompose_at_24 P ⟨nine,del,cut,k1,search⟩ B SL r hr n H (Mixed.by_packing cap) h

#print axioms packing_iff
#print axioms same_number
#print axioms deletion
#print axioms natural_four
#print axioms any_four
#print axioms four_local
#print axioms gap_input
#print axioms cover_at_24
#print axioms decompose_at_24
#print axioms lift_limit
#print axioms lift_local
#print axioms cover_twenty_three
#print axioms with_local_twenty_three
#print axioms with_twenty_three

end Sauer.Links.HereditaryTransfer
