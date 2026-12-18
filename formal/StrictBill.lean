import Receipts
import TwentyOne

/- The last two possible orders require a more expensive projection. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

open Exchange

theorem FirstFailure.expense23 (h : FirstFailure F) (i : Inputs21) (p : v ∈ pts F) :
    11 ≤ nup (Link v F) ∧ 2*nup (Link v F) < tau 2 (Link v F) := by
  have t := h.costly (nine_transfer i.nine) p
  exact ⟨t.eleven i.nine i.tenRemoval,t.high⟩

theorem FirstFailure.indicated (h : FirstFailure F) (i : Inputs21) (p : v ∈ pts F)
    (small : tau 2 (Link v F) ≤ 23) :
    ∃ B, MaximalSize F B ∧ 27 ≤ bill v F B := by
  obtain ⟨M,m⟩ := pack_exists (Link v F)
  obtain ⟨N,n⟩ := pack_exists (Residue v F M)
  obtain ⟨a,b⟩ := h.without_rows p m
  let B := M.image (insert v) ∪ N
  obtain ⟨f,g,s,k⟩ := glue_max m.1 n.1 m.2.1 n.2.1
  obtain ⟨e,price⟩ := h.expense23 i p
  have c : tau 2 (Link v F \ M) ≤ tau 2 (Link v F) := tau_mono sdiff_subset (at_link_size h.sz)
  rw [max_nup m,max_nup n] at a b
  rw [max_nup m] at e price
  have pack : MaximalSize F B := by
    refine ⟨f,g,?_⟩
    intro X sub pk
    have := nup_ge sub pk
    unfold B
    omega
  have size := card_le_card k
  have proj : MaximalSize (Link v F) (Link v B) :=
    ⟨link_sub f,link_packed g,fun _ x y => (m.2.2 _ x y).trans size⟩
  have old := max_nup proj
  rw [max_nup m] at old
  have high := (bills pack h.sz v).2
  obtain ⟨aa,bb⟩ := h.without_rows p proj
  have emp : arrive v F B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X x
    obtain ⟨t,z⟩ := arrives.mp x
    obtain ⟨U,u,c⟩ := proj.hit t
    exact z U u c
  have total := bill_count v F B
  rw [emp,tau_nil] at total
  rw [max_nup m] at aa bb
  exact ⟨B,pack,by omega⟩

theorem last_prices {m n a b s z l ρ t j h : ℕ}
    (w : (m = 22 ∧ n = 14) ∨ (m = 23 ∧ n = 15))
    (lim : 3*b + s < m) (bon : 0 < a → 3*b + s + 1 < m)
    (eq : a + z + b + s = m) (le : l ≤ b)
    (x : t + 2*ρ = a) (y : t ≤ j ∨ t + 2 ≤ 2*j) (p : 3*l + j < m)
    (q : h + z + ρ + (n-10)*b ≤ 13*m + (n-7)*b + s + (n-10)*l) :
    h < 23*n + 4 := by
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [Nat.reduceSub] at q <;> omega

theorem FirstFailure.tight (h : FirstFailure F) (low : UpToNine α) (m : MaximalSize F M)
    (w : (nup F = 22 ∧ (pts F).card = 14) ∨ (nup F = 23 ∧ (pts F).card = 15)) :
    (∑ v ∈ pts F, bill v F M) < 23*(pts F).card + 4 := by
  have pt := h.order low
  obtain ⟨x,v⟩ := card_pos.mp (show 0 < (pts F).card by omega)
  let : Inhabited α := ⟨x⟩
  obtain ⟨ρ,t,j,a,b,c,d⟩ := savings h low m
  rw [max_nup m] at w
  have lim := (h.budget low m).1
  rw [max_nup m] at lim
  have l : longs F M ≤ books F M := sum_le_sum fun _ _ => long_le
  refine last_prices w lim ?_ (tally F M) l a b c d
  intro o
  obtain ⟨U,u⟩ := card_pos.mp o
  obtain ⟨q,y⟩ := in_singles.mp u
  have z := single_bonus m h.sz q y
  have e := h.fail
  rw [max_nup m] at e
  omega


end Sauer.Links
