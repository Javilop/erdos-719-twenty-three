import Profile23

/- The loss on removing a point and charging it to the cheaper side. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

theorem shadow_degree (L : Rows) (u : Point) :
    deg (shadow L) u = orderAt L u := by
  rw [deg_link (uniform_shadow L),degree_eq]

theorem erased_cut (X : Rows) (x : Point) (A : SetOf) :
    internalEdges (removePoint x X) (A.erase x) = internalEdges (removePoint x X) A := by
  ext T
  simp only [internalEdges,removePoint,mem_filter]
  by_cases a : x ∈ T
  · simp [a]
  have sub : T ⊆ A.erase x ↔ T ⊆ A :=
    ⟨fun h => h.trans (erase_subset _ _),
      fun h _ m => mem_erase.mpr ⟨fun e => a (e ▸ m),h m⟩⟩
  have far : Disjoint T (A.erase x) ↔ Disjoint T A := by
    simp only [disjoint_left,mem_erase]
    exact ⟨fun h y m w => h m ⟨fun e => a (e ▸ m),w⟩,fun h _ m w => h m w.2⟩
  rw [sub,far]

theorem after_loss (sz : Uniform 2 X) (n : (pts X).card = 13)
    (floor : ∀ a ∈ pts X, 5 ≤ deg X a) (u : x ∈ pts X) :
    (pts (removePoint x X)).card = 12 ∧ ∀ a ∈ pts (removePoint x X), 4 ≤ deg (removePoint x X) a := by
  have low : ∀ a ∈ (pts X).erase x, 4 ≤ deg (removePoint x X) a := by
    intro a y
    obtain ⟨d,v⟩ := mem_erase.mp y
    have e := floor a v
    unfold deg at e ⊢
    rw [lost sz d.symm]
    by_cases z : x ∈ adj X a
    · rw [card_erase_of_mem z]; omega
    rw [erase_eq_of_notMem z]; omega
  have eq : pts (removePoint x X) = (pts X).erase x := by
    ext a
    constructor
    · intro p
      obtain ⟨T,t,j⟩ := point_iff.mp p
      obtain ⟨h,z⟩ := mem_filter.mp t
      exact mem_erase.mpr ⟨fun e => z (e ▸ j),point_iff.mpr ⟨T,h,j⟩⟩
    intro y
    have l := low a y
    unfold deg at l
    obtain ⟨v,p⟩ := card_pos.mp (show 0 < (adj (removePoint x X) a).card by omega)
    obtain ⟨_,T,t,c,_⟩ := seen_link.mp p
    exact point_iff.mpr ⟨T,t,c⟩
  rw [eq,card_erase_of_mem u,n]
  exact ⟨rfl,low⟩

def Penalty (p e q : ℕ) :=
  (p = 11 → q ≤ 7 → 56 ≤ e ∧ (e = 56 → q ≤ 6)) ∧
  (p = 12 → q ≤ 7 → 60 ≤ e ∧ (e = 60 → q = 6)) ∧
  (13 ≤ p → 8 ≤ q → 63 ≤ e)

theorem deletion_price (a : Costly L) (n : (pts L).card = 13)
    (w : ∀ y ∈ pts L, 5 ≤ orderAt L y) (cut : CutBounds) (u : x ∈ pts L) :
    Penalty (nup L) (shadow L).card (orderAt L x) := by
  let Q := shadow L
  let G := removePoint x Q
  have size := uniform_shadow L
  have eq : pts Q = pts L := shadow_order a.sz
  have e : deg Q x = orderAt L x := shadow_degree L x
  obtain ⟨t,d⟩ := after_loss size ((congrArg Finset.card eq).trans n)
    (by change ∀ y ∈ pts Q, 5 ≤ deg Q y; rw [eq]; intro y v; rw [shadow_degree]; exact w y v)
    (show x ∈ pts Q by rwa [eq])
  have r : Uniform 2 G := fun _ h => size _ (mem_filter.mp h).1
  obtain ⟨c20,c21,c22,c23⟩ := (cut G r t 4 d).1 le_rfl
  have price : ∀ k : ℕ, k + orderAt L x / 2 ≤ 2*nup L + 1 → Sums G k := by
    intro k b A
    obtain ⟨B,_,l⟩ := extend_cut size (notMem_erase x A)
    rw [erased_cut,show deg (shadow L) x = orderAt L x from e] at l
    have y := shadow_cut a.sz B
    have z := a.high
    unfold G Q
    omega
  have q := w x u
  have r := card_lt_card (link_strict u)
  change orderAt L x < (pts L).card at r
  have g : G.card + orderAt L x = (shadow L).card := by
    rw [←e]
    exact removePoint_card size x
  have p20 : 20 + orderAt L x / 2 ≤ 2*nup L + 1 → 50 ≤ G.card := fun h => c20 (price 20 h)
  have p21 : 21 + orderAt L x / 2 ≤ 2*nup L + 1 → 51 ≤ G.card := fun h => c21 (price 21 h)
  have p22 : 22 + orderAt L x / 2 ≤ 2*nup L + 1 → 54 ≤ G.card := fun h => c22 (price 22 h)
  have p23 : 23 + orderAt L x / 2 ≤ 2*nup L + 1 → 56 ≤ G.card := fun h => c23 (price 23 h)
  unfold Penalty
  refine ⟨?_,?_,?_⟩ <;> omega

end Profile


end Sauer.Links
