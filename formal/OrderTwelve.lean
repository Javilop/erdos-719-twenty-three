import LowCharge

/- The lower bound for links with twelve points of support. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

def Forward (p e : ℕ) :=
  (p = 11 ∧ 58 ≤ e) ∨ (p = 12 ∧ 62 ≤ e) ∨
    (p = 13 ∧ 63 ≤ e) ∨ (p = 14 ∧ 65 ≤ e)

def coefficient (p : ℕ) := if p = 14 then 4 else 2
def offset12 (p : ℕ) := if p = 14 then 24 else if p = 11 then 0 else 1

theorem point_line (f : Forward p e) (l : 5 ≤ q) (h : q ≤ 11) (c : e ≤ q+55) :
    coefficient p*q ≤ price p q + offset12 p := by
  have t : ∀ i : Fin 12, 5 ≤ i.val →
      (2*i.val ≤ w11 i.val) ∧ (7 ≤ i.val → 2*i.val ≤ w12 i.val+1) ∧
      (8 ≤ i.val → 2*i.val ≤ w13 i.val+1) ∧ (10 ≤ i.val → 4*i.val ≤ w14 i.val+24) := by
    decide
  obtain ⟨a,b,d,g⟩ := (show 2*q ≤ w11 q ∧ (7 ≤ q → 2*q ≤ w12 q+1) ∧
      (8 ≤ q → 2*q ≤ w13 q+1) ∧ (10 ≤ q → 4*q ≤ w14 q+24) from t ⟨q,by omega⟩ l)
  rcases f with ⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩ <;>
    simp [price,offset12,coefficient] <;> omega

theorem long_line (i : Inputs21) (w : Weights) (a : Costly L) (n : (pts L).card = 12)
    (f : Forward (nup L) (shadow L).card) : 232 ≤ 3*L.card := by
  have l : ∀ x ∈ pts L, coefficient (nup L)*orderAt L x ≤ sizeAt L x + offset12 (nup L) := by
    intro x h
    obtain ⟨q,_,g⟩ := entry i w a (by omega) h
    have d := card_lt_card (link_strict h)
    have c := point_deletion a.sz h n.le
    exact (point_line f q (by unfold orderAt; omega) c).trans (Nat.add_le_add_right g _)
  have g : (∑ x ∈ pts L, orderAt L x) = 2*(shadow L).card := sum_degrees a.sz
  have b : (∑ x ∈ pts L, sizeAt L x) = 3*L.card := link_card_sum a.sz
  have t := sum_le_sum l
  rw [←mul_sum,g,sum_add_distrib,b,sum_const,smul_eq_mul,n] at t
  unfold Forward at f
  unfold coefficient offset12 at t
  split_ifs at t <;> omega

theorem twelve_points (i : Inputs21) (w : Weights) (cl : Clusters)
    (c : CutBounds) (res : Residual) (a : Costly L) (n : (pts L).card = 12) : 78 ≤ L.card := by
  have lo := a.eleven i.nine i.tenRemoval
  have high := a.high
  have quick := six_side a.sz (by omega) (k:=0) (by decide) (Nat.zero_le _)
  rw [n,show Nat.choose (12-6) 2 = 15 by decide] at quick
  have u := uniform_shadow L
  have r := shadow_order a.sz
  have n' : (pts (shadow L)).card = 12 := (congrArg Finset.card r).trans n
  have md : ∀ x ∈ pts (shadow L), 5 ≤ deg (shadow L) x := by
    rw [r]
    intro x h
    rw [shadow_degree]
    exact (entry i w a (by omega) h).1
  have sn : Sums (shadow L) (2*nup L+1) := fun A => high.trans_le (shadow_cut a.sz A)
  have cut : ∀ k, k ≤ 2*nup L + 1 → Sums (shadow L) k :=
    fun k z A => z.trans (sn A)
  obtain ⟨d,y⟩ := c (shadow L) u n' 5 md
  have t := (d (by decide)).2.2.2 (cut 23 (by omega))
  obtain ⟨s1,s2,s3⟩ := y le_rfl
  have d1 : 12 ≤ nup L → 60 ≤ (shadow L).card := fun h => s1 (cut 25 (by omega))
  have d2 : 13 ≤ nup L → 63 ≤ (shadow L).card := fun h => s2 (cut 27 (by omega))
  have d3 : 14 ≤ nup L → 65 ≤ (shadow L).card := fun h => s3 (cut 29 (by omega))
  by_cases f : Forward (nup L) (shadow L).card
  · have := long_line i w a n f
    omega
  unfold Forward at f
  have e := over_sum a w i (by omega)
  rcases res _ u n' md (nup L) (by omega) sn with z|⟨p,z⟩
  · omega
  have b : ShortCase L := ⟨a,n,p,i,w,cl⟩
  rcases z with ⟨u,h,s,x,j,y,k,l,v⟩|⟨u,V,W,h,k⟩
  · rw [r] at h
    exact (v (b.clique h s j k l)).elim
  have g := h.raised b
  omega

end Profile


end Sauer.Links
