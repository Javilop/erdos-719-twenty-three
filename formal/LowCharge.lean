import LowFive

/- The extra cost for the two low residual shadows. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

def corePrice (Q : Rows) (p : ℕ) := ∑ x ∈ pts Q, price p (deg Q x)

structure Extra (Q : Rows) (u : Point) (V W : SetOf) : Prop where
  active : u ∈ pts Q
  low : deg Q u = 5
  inner : V ⊆ adj Q u
  outer : W ⊆ Outside Q u
  tenIn : ∀ x ∈ V, deg Q x = 10
  tenOut : ∀ x ∈ W, deg Q x = 10
  meet : ∀ x ∈ V, ∀ y ∈ W, x ∈ adj Q y

/-- Precisely the four sizes for which a cut alone did not suffice. -/
def Residual : Prop :=
  ∀ (Q : Rows), Uniform 2 Q → (pts Q).card = 12 → (∀ a ∈ pts Q, 5 ≤ deg Q a) →
    ∀ p : ℕ, ((p = 11 ∧ (Q.card = 56 ∨ Q.card = 57)) ∨
       (p = 12 ∧ (Q.card = 60 ∨ Q.card = 61))) → Sums Q (2*p+1) →
    232 ≤ corePrice Q p ∨ (p = 11 ∧ (
      (∃ u ∈ pts Q, deg Q u = 5 ∧ ∃ x ∈ adj Q u, ∃ y ∈ adj Q u, x ≠ y ∧ y ∉ adj Q x) ∨
      ∃ (u : Point) (V W : SetOf), Extra Q u V W ∧
        232 ≤ corePrice Q p + min (V.card-1) (2*W.card)))

variable {u : Point} {V W : SetOf}

theorem Extra.bonus (a : ShortCase L) (r : Extra (shadow L) u V W)
    (many : 2 ≤ (V.filter (fun x => sizeAt L x = 20)).card)
    (y : Point) (t : y ∈ W) : 22 ≤ sizeAt L y := by
  obtain ⟨i,p,j,q,ne⟩ := one_lt_card.mp many
  obtain ⟨m,e⟩ := mem_filter.mp p
  obtain ⟨n,f⟩ := mem_filter.mp q
  have us := r.active
  have ys := r.outer t
  have g := (mem_erase.mp (mem_sdiff.mp ys).1).2
  rw [shadow_order a.costly.sz] at us g
  have ki := r.meet i m y t
  have kj := r.meet j n y t
  obtain ⟨s,h⟩ := a.external us r.low (r.inner m) (r.tenIn _ m) e ys ki
  obtain ⟨v,l⟩ := a.external us r.low (r.inner n) (r.tenIn _ n) f ys kj
  have small : ((Outside (shadow L) u).erase y).card = 5 := by
    rw [card_erase_of_mem ys]
    unfold Outside
    rw [card_sdiff_of_subset (show adj (shadow L) u ⊆ (pts (shadow L)).erase u from link_pts _ _),card_erase_of_mem r.active,shadow_order a.costly.sz,
      a.order,show (adj (shadow L) u).card = 5 from r.low]
  have z := (card_le_card (union_subset s v)).trans small.le
  by_contra! no
  obtain ⟨c,D,w⟩ := a.double g (r.tenOut _ t) (by omega)
  rw [adj_shadow] at ki kj
  have upper := w.both ki kj ne (Subset.refl _) (Subset.refl _)
    (fun p => (mem_sdiff.mp (mem_erase.mp (s p)).2).2 (r.inner n))
    (fun p => (mem_sdiff.mp (mem_erase.mp (v p)).2).2 (r.inner m)) h l
  have := card_union_add_card_inter (adj (Link y L) i) (adj (Link y L) j)
  omega

def over (L : Rows) (x : Point) := sizeAt L x - price (nup L) (orderAt L x)

theorem over_sum (a : Costly L) (w : Weights) (i : Inputs21) (n : (pts L).card ≤ 13) :
    corePrice (shadow L) (nup L) + (∑ x ∈ pts L, over L x) = 3*L.card := by
  have point : ∀ x ∈ pts L, price (nup L) (deg (shadow L) x) + over L x = sizeAt L x := by
    intro x h
    rw [shadow_degree]
    exact Nat.add_sub_of_le (entry i w a n h).2.2
  unfold corePrice
  rw [shadow_order a.sz,←sum_add_distrib,sum_congr rfl point]
  exact link_card_sum a.sz

theorem over_part {k : ℕ} (a : ShortCase L) (sub : V ⊆ pts L)
    (d : ∀ x ∈ V, deg (shadow L) x = 10) (e : ∀ x ∈ V, 20 + k ≤ sizeAt L x) :
    k*V.card ≤ ∑ x ∈ pts L, over L x := by
  have b : ∀ x ∈ V, k ≤ over L x := by
    intro x u
    have q := d x u
    rw [shadow_degree] at q
    unfold over
    rw [a.value,q,show price 11 10 = 20 by rfl]
    have := e x u
    omega
  have r := sum_le_sum b
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at r
  exact r.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

theorem Extra.raised (a : ShortCase L) (r : Extra (shadow L) u V W) :
    min (V.card-1) (2*W.card) ≤ ∑ x ∈ pts L, over L x := by
  by_cases many : 2 ≤ (V.filter (fun x => sizeAt L x = 20)).card
  · have s : W ⊆ pts L := by
      intro y p
      have l := (mem_erase.mp (mem_sdiff.mp (r.outer p)).1).2
      rwa [shadow_order a.costly.sz] at l
    exact (min_le_right _ _).trans (over_part a s r.tenOut (r.bonus a many))
  let I := V.filter (fun x => sizeAt L x ≠ 20)
  have incl : I ⊆ V := filter_subset _ _
  have sub : I ⊆ pts L := by
    intro x p
    have l := in_pts (r.inner (incl p))
    rwa [shadow_order a.costly.sz] at l
  have cheap : ∀ x ∈ I, 20+1 ≤ sizeAt L x := by
    intro x p
    have d := r.tenIn x (incl p)
    rw [shadow_degree] at d
    have b := (entry a.prior a.weights a.costly (a.order.le.trans (by decide)) (sub p)).2.2
    rw [d,a.value,show price 11 10 = 20 by rfl] at b
    have ne : sizeAt L x ≠ 20 := (mem_filter.mp p).2
    omega
  have v := over_part a sub (fun x p => r.tenIn x (incl p)) cheap
  have t : (V.filter (fun x => sizeAt L x = 20)).card + I.card = V.card :=
    card_filter_add_card_filter_not (s:=V) (fun x => sizeAt L x = 20)
  omega

end Profile


end Sauer.Links
