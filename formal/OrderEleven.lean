import FivePlusFive

/- Every expensive link on eleven vertices needs at least seventy-eight triples. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

theorem order11 (a : Costly L) (n : (pts L).card = 11) (low : 11 ≤ nup L) :
    nup L ≤ 12 ∧ 31 + 2*nup L ≤ (shadow L).card := by
  have p := a.high
  have h := missing_size a.sz
  rw [n,show Nat.choose 11 2 = 55 by decide] at h
  have lim := six_side a.sz (by omega) (k:=min 3 (missingPairs L).card)
    (min_le_left _ _) (min_le_right _ _)
  rw [n,show Nat.choose (11-6) 2 = 10 by decide] at lim
  omega

theorem point11 (i : Inputs21) (w : Weights) (z : Splits)
    (a : Costly L) (n : (pts L).card = 11) (u : x ∈ pts L) :
    2*orderAt L x + 2 ≤ sizeAt L x := by
  have p := a.eleven i.nine i.tenRemoval
  obtain ⟨r,k⟩ := order11 a n p
  have lim := point_deletion_11 a.sz u n.le
  have low := a.high
  have b := card_lt_card (link_strict u)
  have high : orderAt L x ≤ 10 := by unfold orderAt; omega
  have use : 8 ≤ orderAt L x := by unfold orderAt; omega
  have t : ((pts L).erase x).card = 10 := by rw [card_erase_of_mem u,n]
  by_cases e : nup L = 11
  · have c := test i a (by omega) u
    rw [e,show min 11 15 = 11 by decide] at c
    have d : price 11 (orderAt L x) ≤ sizeAt L x := (w _ _ c).2
    have no : ¬(orderAt L x = 9 ∧ sizeAt L x = 19 ∨ orderAt L x = 10 ∧ sizeAt L x ≤ 21) := by
      intro y
      have j := split_bill a.sz u n (z _ c _ t (link_pts _ _) y)
      omega
    rcases show orderAt L x = 8 ∨ orderAt L x = 9 ∨ orderAt L x = 10 by omega with q|q|q <;>
      rw [q] at d <;> simp [price,w11] at d <;> omega
  have ord : orderAt L x = 10 := by unfold orderAt; omega
  have xsz : Uniform 2 (Link x L) := at_link_size a.sz
  have many : ∀ y ∈ pts (Link x L), 5 ≤ (Link y (Link x L)).card := by
    intro y v
    rw [←deg_link xsz]
    by_contra! h
    have l := link_pts L x
    have s := split_bill a.sz u n (cheap_vertex l t (l v) (by omega))
    omega
  have total := sum_le_sum many
  rw [sum_const,smul_eq_mul,link_card_sum xsz] at total
  change orderAt L x * 5 ≤ 2*sizeAt L x at total
  omega

theorem eleven_points (i : Inputs21) (w : Weights) (z : Splits)
    (a : Costly L) (n : (pts L).card = 11) : 78 ≤ L.card := by
  have y := sum_le_sum (s:=pts L) fun x p => point11 i w z a n (x:=x) p
  have g : (∑ x ∈ pts L, orderAt L x) = 2*(shadow L).card := sum_degrees a.sz
  have b : (∑ x ∈ pts L, sizeAt L x) = 3*L.card := link_card_sum a.sz
  rw [sum_add_distrib,←mul_sum,g,sum_const,smul_eq_mul,n,b] at y
  have t := a.eleven i.nine i.tenRemoval
  have := order11 a n t
  omega

end Profile


end Sauer.Links
