import LowLines

/- Two independent billing rules for the graph at a pair of vertices. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

theorem line_total (a : Costly L) (n : (pts L).card = 13)
    (small : ∀ x ∈ pts L, 5 ≤ orderAt L x) (cut : CutBounds) (low : 11 ≤ nup L) :
    217 + (if 13 ≤ nup L then 22 else 0) ≤ sumPrice L (pick (nup L)) := by
  have b := spread a n small
  obtain ⟨l1,l2,l3,l4,l5⟩ := card_cases b
  have t := total_line a n small cut
  have floor := edge_floor a n small
  have d : 0 < (Low L).card →
      (nup L = 11 → 56 ≤ (shadow L).card) ∧ (nup L = 12 → 60 ≤ (shadow L).card) := by
    intro g
    obtain ⟨x,h⟩ := card_pos.mp g
    obtain ⟨u,v⟩ := mem_filter.mp h
    have r := deletion_price a n small cut u
    exact ⟨fun p => (r.1 p v).1,fun p => (r.2.1 p v).1⟩
  have extra : nup L = 12 → (shadow L).card = 60 → (Low L).card ≤ excess L := by
    intro v h
    have w : ∀ x ∈ Low L, 1 ≤ orderAt L x - 5 := by
      intro x i
      obtain ⟨r,z⟩ := mem_filter.mp i
      rw [((deletion_price a n small cut r).2.1 v z).2 h]
    simpa [excess] using sum_le_sum w
  have y : 13 ≤ nup L → 63 ≤ (shadow L).card := by
    intro m
    by_contra! h
    have q : ∀ x ∈ pts L, orderAt L x ≤ 7 := by
      intro x r
      have := (deletion_price a n small cut r).2.2 m
      omega
    have s := sum_le_sum q
    have e : (∑ x ∈ pts L, orderAt L x) = 2*(shadow L).card := sum_degrees a.sz
    rw [e,sum_const,smul_eq_mul,n] at s
    omega
  by_cases v : nup L = 12
  · have := extra v
    unfold fee fixed increment offset at t
    rw [if_pos v,if_pos v,if_pos v,if_pos v] at t
    rw [if_neg (show ¬13 ≤ nup L by omega)]
    have z : (Low L).card = 0 ∨ 60 ≤ (shadow L).card :=
      or_iff_not_imp_left.mpr fun w => (d (by omega)).2 v
    omega
  unfold fee fixed increment offset at t
  rw [if_neg v,if_neg v,if_neg v,if_neg v] at t
  by_cases c : nup L = 11
  · rw [if_neg (show ¬13 ≤ nup L by omega)]
    have z : (Low L).card = 0 ∨ 56 ≤ (shadow L).card :=
      or_iff_not_imp_left.mpr fun w => (d (by omega)).1 c
    split at t <;> omega
  have k : 13 ≤ nup L := by omega
  rw [if_pos k]
  have z := l5 (y k)
  rw [if_neg (by omega)] at t
  omega

theorem swap_link (F : Rows) (u v : Point) : Link u (Link v F) = Link v (Link u F) := by
  by_cases h : u = v
  · rw [h]
  ext T
  simp only [at_link,mem_insert,not_or,insert_comm u v,h,Ne.symm h]
  tauto

theorem thirteen_points (i : Inputs21) (w : Weights) (cut : CutBounds)
    (h : FirstFailure G) (order : (pts G).card = 14) (cap : nup G ≤ 23)
    (v : x ∈ pts G) (n : (pts (Link x G)).card = 13) :
    73 ≤ (Link x G).card := by
  let L := Link x G
  have a := h.costly (nine_transfer i.nine) v
  have d := fun u y => entry i w a n.le (x:=u) y
  have r := (h.expense23 i v).1
  have b := line_total a n (fun u y => (d u y).1) cut r
  by_cases nxt : 13 ≤ nup L
  · have part : pts L ⊆ (pts G).erase x := by
      intro u j
      obtain ⟨ne,T,t,_,p⟩ := seen_link.mp j
      exact mem_erase.mpr ⟨ne.symm,point_iff.mpr ⟨T,t,p⟩⟩
    have z : (∑ u ∈ pts L, surcharge G u) + surcharge G x ≤ 13 :=
      calc
        _ ≤ (∑ u ∈ (pts G).erase x, surcharge G u) + surcharge G x :=
          Nat.add_le_add_right (sum_le_sum_of_subset_of_nonneg part (fun _ _ _ => Nat.zero_le _)) _
        _ = (∑ u ∈ pts G, surcharge G u) := sum_erase_add _ _ v
        _ ≤ 13 := h.surcharge i cap order
    have j : ∀ u ∈ pts L, price (pick (nup L)) (orderAt L u) ≤
        sizeAt L u + 2*surcharge G u := by
      intro u y
      obtain ⟨e,m⟩ := mem_erase.mp (part y)
      have a' := h.costly (nine_transfer i.nine) m
      have o := card_lt_card (link_strict m)
      have q : x ∈ pts (Link u G) := by
        obtain ⟨_,T,t,a,b⟩ := seen_link.mp y
        exact seen_link.mpr ⟨e,T,t,b,a⟩
      obtain ⟨_,small,c⟩ := entry i w a' (by omega) q
      have g := surcharge_table (h.expense23 i m).1 small
      have e' : w11 (orderAt (Link u G) x) ≤ sizeAt (Link u G) x + 2*surcharge G u :=
        g.trans (Nat.add_le_add_right c _)
      unfold orderAt sizeAt at e'
      rw [swap_link G x u] at e'
      rw [show pick (nup L) = 11 from if_neg (by omega)]
      exact e'
    have g := sum_le_sum j
    have eq : ∑ u ∈ pts L, sizeAt L u = 3*L.card := link_card_sum a.sz
    rw [sum_add_distrib,←mul_sum,eq] at g
    change 217 + (if 13 ≤ nup L then 22 else 0) ≤ sumPrice L (pick (nup L)) at b
    rw [if_pos nxt] at b
    unfold sumPrice at b
    have ux : 2 ≤ surcharge G x := by unfold surcharge; unfold L at nxt; omega
    change 73 ≤ L.card
    omega
  have j : ∀ u ∈ pts L, price (pick (nup L)) (orderAt L u) ≤ sizeAt L u := by
    intro u y
    have eq : pick (nup L) = nup L := by unfold pick; unfold L at *; split <;> omega
    rw [eq]
    exact (d u y).2.2
  have g : sumPrice L (pick (nup L)) ≤ 3*L.card := (sum_le_sum j).trans (link_card_sum a.sz).le
  have z : 217 ≤ sumPrice L (pick (nup L)) := le_trans (Nat.le_add_right _ _) b
  change 73 ≤ L.card
  omega

end Profile


end Sauer.Links
