import OrderTwelve

/- The final comparison at twelve to fourteen active points and transfer back to arbitrary carriers. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

/-- Previous seven bounded inputs and the graph and shadow tests of the present article. -/
structure Inputs23 : Prop extends Inputs21 where
  weights : Profile.Weights
  cuts : Profile.CutBounds
  splits : Profile.Splits
  clusters : Profile.Clusters
  residual : Profile.Residual

namespace Profile

theorem exclude (i : Inputs23) {G : Rows} (h : FirstFailure G)
    (lo : 22 ≤ nup G) (hi : nup G ≤ 23) : False := by
  have n := h.order (nine_transfer i.nine)
  have size := h.small23 i.toInputs21 lo hi
  have entry : ∀ x ∈ pts G, 73 ≤ (Link x G).card ∧
      ((pts G).card ≤ 13 → 78 ≤ (Link x G).card) := by
    intro x p
    have d := h.costly (nine_transfer i.nine) p
    have y := card_lt_card (link_strict p)
    have z := d.order
    by_cases q : (pts (Link x G)).card = 13
    · have b := thirteen_points i.toInputs21 i.weights i.cuts h (by omega) hi p q
      exact ⟨b,by omega⟩
    by_cases t : (pts (Link x G)).card = 12
    · have b := twelve_points i.toInputs21 i.weights i.clusters i.cuts i.residual d t
      omega
    have b := eleven_points i.toInputs21 i.weights i.splits d (by omega)
    omega
  by_cases small : (pts G).card ≤ 13
  · have total := sum_le_sum (s:=pts G) fun x p => (entry x p).2 small
    rw [sum_const,smul_eq_mul,link_card_sum h.sz] at total
    by_cases first : (pts G).card ≤ 12
    · obtain ⟨c,u,p⟩ := blocksTwelve_spec
      have z := cap_by_blocks (by decide) h.sz first (nup_bound.mpr hi) c (by decide) u p
      rw [show Nat.choose 12 4 = 495 by decide] at z
      omega
    obtain ⟨c,u,p⟩ := blocksThirteen_spec
    have z := cap_by_blocks (by decide) h.sz small (nup_bound.mpr hi) c (by decide) u p
    rw [show Nat.choose 13 4 = 715 by decide] at z
    omega
  have total := sum_le_sum (s:=pts G) fun x p => (entry x p).1
  rw [sum_const,smul_eq_mul,link_card_sum h.sz] at total
  obtain ⟨c,u,p⟩ := blocksFourteen_spec
  have z := cap_by_blocks (by decide) h.sz (by omega) (nup_bound.mpr hi) c (by decide) u p
  rw [show Nat.choose 14 4 = 1001 by decide] at z
  omega

end Profile

theorem next_bound (i : Inputs23) (low : 21 ≤ b) (high : b ≤ 22)
    (prior : ∀ A : Profile.Rows, Uniform 4 A → Limited b A → Paid 3 A)
    (univ : ∀ A : Family α, Uniform 4 A → Limited b A → Paid 3 A)
    (G : Family α) (sz : Uniform 4 G) (lim : Limited (b+1) G) : Paid 3 G := by
  have highG := nup_bound.mp lim
  by_cases small : nup G ≤ b
  · exact univ G sz (nup_bound.mpr small)
  by_contra denial
  have h : FirstFailure G := by
    refine ⟨sz,lt_of_not_ge (mt (paid_iff sz).mpr denial),?_⟩
    intro H s a
    exact univ H (fun _ z => sz _ (s z)) (nup_bound.mpr (by omega))
  have o := h.small23 i.toInputs21 (by omega) (by omega)
  obtain ⟨f,g⟩ := assign (by decide : 0 < 14) (by omega : (pts G).card ≤ 14)
  have w := g.uniform inside_pts sz
  have eq := g.nup_eq
  have a : FirstFailure (ren f G) := by
    refine ⟨w,lt_of_not_ge (mt (paid_iff w).mpr (fun t => denial (paid_transfer g t))),?_⟩
    intro H s a
    exact prior H (fun _ z => w _ (s z)) (nup_bound.mpr (by omega))
  exact Profile.exclude i a (by omega) (by omega)

theorem through_twenty_two (i : Inputs23) (G : Family α) (sz : Uniform 4 G)
    (lim : Limited 22 G) : Paid 3 G :=
  next_bound (b:=21) i (by decide) (by decide) (through_twenty_one i.toInputs21)
    (through_twenty_one i.toInputs21) G sz lim

theorem through_twenty_three (i : Inputs23) (G : Family α) (sz : Uniform 4 G)
    (lim : Limited 23 G) : Paid 3 G :=
  next_bound (b:=22) i (by decide) (by decide) (through_twenty_two i)
    (through_twenty_two i) G sz lim


end Sauer.Links
