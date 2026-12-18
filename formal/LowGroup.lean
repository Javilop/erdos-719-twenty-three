import LowCost23

/- Only one degree subset is needed, the points of degree at least eight. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

theorem part_count (L : Rows) (I : SetOf) :
    (∑ x ∈ I, orderAt L x) ≤ (shadow L).card + I.card.choose 2 := by
  let Q := shadow L
  let A := Q.filter (fun T => T ⊆ I)
  have bd : A.card ≤ I.card.choose 2 := pairs_cap
    (fun _ t => uniform_shadow _ _ (mem_filter.mp t).1) (fun _ t => (mem_filter.mp t).2)
  have h : (∑ x ∈ I, orderAt L x) = ∑ x ∈ I, (Link x Q).card :=
    sum_congr rfl fun x _ => (degree_eq L x).symm
  have one : ∀ T ∈ Q, (I.filter fun x => x ∈ T).card ≤ 1 + if T ⊆ I then 1 else 0 := by
    intro T t
    have d := uniform_shadow L T t
    let B := I.filter fun x => x ∈ T
    have sub : B ⊆ T := fun _ c => (mem_filter.mp c).2
    have z := card_le_card sub
    by_cases q : T ⊆ I
    · rw [if_pos q]; exact z.trans d.le
    have b : T.card > B.card := card_lt_card
      ⟨sub,fun a => q (a.trans (filter_subset _ I))⟩
    rw [if_neg q]
    change B.card ≤ _
    omega
  rw [h,link_count]
  apply (sum_le_sum one).trans
  rw [sum_add_distrib,←card_filter,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add_left bd _

def Low (L : Rows) := (pts L).filter (fun x => orderAt L x ≤ 7)
def excess (L : Rows) := ∑ x ∈ Low L, (orderAt L x - 5)
def sumPrice (L : Rows) (p : ℕ) := ∑ x ∈ pts L, price p (orderAt L x)

structure Spread (e k d h : ℕ) : Prop where
  split : k + h = 13
  top : 2*e ≤ 5*k + d + 12*h
  sides : 2*e ≤ 5*k + d + e + h.choose 2
  range : d ≤ 2*k

theorem low_degree (L : Rows) (small : ∀ a ∈ pts L, 5 ≤ orderAt L a) :
    (∑ x ∈ Low L, orderAt L x) = 5*(Low L).card + excess L := by
  have a : ∀ x ∈ Low L, orderAt L x = 5 + (orderAt L x - 5) := by
    intro x u
    have := small x (mem_filter.mp u).1
    omega
  rw [sum_congr rfl a,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm]
  rfl

theorem spread (a : Costly L) (n : (pts L).card = 13) (small : ∀ x ∈ pts L, 5 ≤ orderAt L x) :
    Spread (shadow L).card (Low L).card (excess L) (pts L \ Low L).card := by
  let A := pts L \ Low L
  have sub : Low L ⊆ pts L := filter_subset _ _
  have s : (∑ x ∈ A, orderAt L x) + (5*(Low L).card + excess L) = 2*(shadow L).card := by
    rw [←low_degree L small]
    exact (sum_sdiff sub).trans (sum_degrees a.sz)
  have b : (∑ x ∈ A, orderAt L x) ≤ 12*A.card := by
    have c := sum_le_sum (s:=A) fun x p => show orderAt L x ≤ 12 from by
      have l := card_lt_card (link_strict (mem_sdiff.mp p).1)
      unfold orderAt
      omega
    rwa [sum_const,smul_eq_mul,Nat.mul_comm] at c
  have y := part_count L A
  refine ⟨?_,?_,?_,?_⟩
  · rw [card_sdiff_of_subset sub]; have := card_le_card sub; omega
  · change _ ≤ _ + 12*A.card
    omega
  · change _ ≤ _ + A.card.choose 2
    omega
  have c := sum_le_sum (s:=Low L) fun x p =>
    show orderAt L x - 5 ≤ 2 from by have := (mem_filter.mp p).2; omega
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at c
  exact c

theorem edge_floor (a : Costly L) (n : (pts L).card = 13)
    (small : ∀ x ∈ pts L, 5 ≤ orderAt L x) : 4*nup L + 8 ≤ (shadow L).card := by
  have h := GreedyCut.save (uniform_shadow L) (by rw [shadow_order a.sz,n])
    (by rw [shadow_order a.sz]; intro v p; rw [degree_eq]; exact small v p)
    (shadow_cut a.sz)
  rw [shadow_order a.sz,n] at h
  have := a.high
  omega

end Profile


end Sauer.Links
