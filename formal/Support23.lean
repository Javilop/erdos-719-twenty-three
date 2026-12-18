import StrictBill

/- The support of a first obstruction with packing number at most twenty-three. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem FirstFailure.charge23 (h : FirstFailure F) (i : Inputs21) (upper : nup F ≤ 23) :
    (∑ v ∈ pts F, tau 2 (Link v F)) + 2 ≤ 14*nup F + 7*((pts F).card-10) := by
  obtain ⟨M,m⟩ := pack_exists F
  obtain ⟨p,q⟩ := h.budget (nine_transfer i.nine) m
  have a := Nat.mul_le_mul_left ((pts F).card-10) (show books F M ≤ 7 by omega)
  rw [mul_comm _ 7] at a
  omega

theorem FirstFailure.small23 (h : FirstFailure F) (i : Inputs21)
    (lower : 22 ≤ nup F) (upper : nup F ≤ 23) : (pts F).card + 9 ≤ nup F := by
  have low : UpToNine α := nine_transfer i.nine
  have order := h.order low
  have c := h.charge23 i upper
  have all : ∀ v ∈ pts F, 23 ≤ tau 2 (Link v F) := by
    intro v p
    have := h.expense23 i p
    omega
  have b := sum_le_sum all
  rw [sum_const,smul_eq_mul] at b
  by_contra! no
  have w : (nup F = 22 ∧ (pts F).card = 14) ∨ (nup F = 23 ∧ (pts F).card = 15) := by omega
  have find : ∃ v ∈ pts F, tau 2 (Link v F) ≤ 23 := by
    by_contra! bad
    have z := sum_le_sum (s:=pts F) (fun u y => show 24 ≤ tau 2 (Link u F) from bad u y)
    rw [sum_const,smul_eq_mul] at z
    omega
  obtain ⟨v,p,t⟩ := find
  obtain ⟨M,m,l⟩ := h.indicated i p t
  have bound := h.tight low m w
  have a : ∀ u ∈ pts F, 23 + (if u = v then 4 else 0) ≤ bill u F M := by
    intro u y
    by_cases e : u = v
    · simpa [e] using l
    simpa [e] using (all u y).trans (bills m h.sz u).1
  have z := sum_le_sum a
  rw [sum_add_distrib,sum_const,smul_eq_mul] at z
  have single : ∑ u ∈ pts F, (if u = v then 4 else 0 : ℕ) = 4 := by simp [p]
  rw [single] at z
  omega

def surcharge (F : Family α) (v : α) := nup (Link v F) - 11

theorem FirstFailure.surcharge (h : FirstFailure F) (i : Inputs21)
    (upper : nup F ≤ 23) (order : (pts F).card = 14) :
    (∑ v ∈ pts F, Sauer.Links.surcharge F v) ≤ 13 := by
  have price := h.charge23 i upper
  have a : ∀ v ∈ pts F, 23 + 2*(Sauer.Links.surcharge F v) ≤ tau 2 (Link v F) := by
    intro v y
    have := h.expense23 i y
    unfold Sauer.Links.surcharge
    omega
  have c := sum_le_sum a
  rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at c
  omega


end Sauer.Links
