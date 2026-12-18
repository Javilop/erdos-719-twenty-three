import LowGroup

/- Small integer inequalities for the thirteen-point count. The first is a cut by the size of the high class. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

set_option maxHeartbeats 1400000 in
theorem card_cases {k d h : ℕ} (b : Spread e k d h) :
    (57 ≤ e → 868 + 23*k ≤ 6*e + 624 + 9*d) ∧
    (e = 56 → 868 + 23*k ≤ 6*e + 624 + 13*d) ∧
    (61 ≤ e → 868 + 17*k ≤ 10*e + 312 + 7*d) ∧
    (e = 60 → k ≤ d → 868 + 17*k ≤ 10*e + 312 + 7*d) ∧
    (63 ≤ e → 956 + 23*k ≤ 6*e + 624 + 9*d) := by
  have values : ∀ i : Fin 14, (i.val = 0 ∧ i.val.choose 2 = 0) ∨
    (i.val = 1 ∧ i.val.choose 2 = 0) ∨
    (i.val = 2 ∧ i.val.choose 2 = 1) ∨
    (i.val = 3 ∧ i.val.choose 2 = 3) ∨
    (i.val = 4 ∧ i.val.choose 2 = 6) ∨
    (i.val = 5 ∧ i.val.choose 2 = 10) ∨
    (i.val = 6 ∧ i.val.choose 2 = 15) ∨
    (i.val = 7 ∧ i.val.choose 2 = 21) ∨
    (i.val = 8 ∧ i.val.choose 2 = 28) ∨
    (i.val = 9 ∧ i.val.choose 2 = 36) ∨
    (i.val = 10 ∧ i.val.choose 2 = 45) ∨
    (i.val = 11 ∧ i.val.choose 2 = 55) ∨
    (i.val = 12 ∧ i.val.choose 2 = 66) ∨
    (i.val = 13 ∧ i.val.choose 2 = 78) := by decide
  obtain ⟨r,s,t,u⟩ := b
  have w := values ⟨h,by omega⟩
  change (h = 0 ∧ h.choose 2 = 0) ∨
    (h = 1 ∧ h.choose 2 = 0) ∨
    (h = 2 ∧ h.choose 2 = 1) ∨
    (h = 3 ∧ h.choose 2 = 3) ∨
    (h = 4 ∧ h.choose 2 = 6) ∨
    (h = 5 ∧ h.choose 2 = 10) ∨
    (h = 6 ∧ h.choose 2 = 15) ∨
    (h = 7 ∧ h.choose 2 = 21) ∨
    (h = 8 ∧ h.choose 2 = 28) ∨
    (h = 9 ∧ h.choose 2 = 36) ∨
    (h = 10 ∧ h.choose 2 = 45) ∨
    (h = 11 ∧ h.choose 2 = 55) ∨
    (h = 12 ∧ h.choose 2 = 66) ∨
    (h = 13 ∧ h.choose 2 = 78) at w
  rcases w with ⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩ <;> omega

def fee (p : ℕ) := if p = 12 then 5 else 3
def fixed (p : ℕ) := if p = 12 then 24 else 48
def offset (p : ℕ) := if p = 12 then 17 else 23
def increment (p e : ℕ) := if p = 12 then 7 else if p = 11 ∧ e = 56 then 13 else 9
def pick (p : ℕ) := if p = 12 then 12 else 11

theorem row_low (lo : 5 ≤ q) (hi : q ≤ 7) (pen : Penalty p e q) :
    fee p*q + fixed p + increment p e*(q-5) ≤ 4*price (pick p) q + offset p := by
  have v := pen.1
  rcases show q = 5 ∨ q = 6 ∨ q = 7 by omega with rfl|rfl|rfl <;>
    by_cases h : p = 12 <;> simp [fee,fixed,increment,price,pick,offset,h,w11,w12] <;>
      split <;> omega

theorem row_high (lo : 8 ≤ q) (hi : q ≤ 12) (p : ℕ) :
    fee p*q + fixed p ≤ 4*price (pick p) q := by
  rcases show q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 by omega with rfl|rfl|rfl|rfl|rfl <;>
    by_cases h : p = 12 <;> simp [fee,fixed,price,pick,h,w11,w12]

theorem total_line (a : Costly L) (n : (pts L).card = 13)
    (small : ∀ x ∈ pts L, 5 ≤ orderAt L x) (cut : CutBounds) :
    fee (nup L)*(2*(shadow L).card) + 13*fixed (nup L) +
      increment (nup L) (shadow L).card*excess L ≤
      4*sumPrice L (pick (nup L)) + offset (nup L)*(Low L).card := by
  let p := nup L
  let w := increment p (shadow L).card
  have l : ∀ x ∈ pts L, fee p*orderAt L x + fixed p +
      (if orderAt L x ≤ 7 then w*(orderAt L x-5) else 0) ≤
      4*price (pick p) (orderAt L x) + (if orderAt L x ≤ 7 then offset p else 0) := by
    intro x h
    by_cases v : orderAt L x ≤ 7
    · rw [if_pos v,if_pos v]
      exact row_low (small x h) v (deletion_price a n small cut h)
    rw [if_neg v,if_neg v,add_zero,add_zero]
    have := card_lt_card (link_strict h)
    apply row_high (by omega)
    unfold orderAt
    omega
  have t := sum_le_sum l
  have j : (∑ x ∈ pts L, orderAt L x) = 2*(shadow L).card := sum_degrees a.sz
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,j,sum_const,smul_eq_mul,n,←sum_filter,←mul_sum,
      sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul,Nat.mul_comm _ (offset p)] at t
  exact t

end Profile


end Sauer.Links
