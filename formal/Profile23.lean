import Support23

/- The finite graph weights, on at most twelve active points. Isolated labels are ignored. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
abbrev Point := Fin 14
abbrev SetOf := Finset Point
abbrev Rows := Family Point
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

def w11 : ℕ → ℕ
  | 5 => 10
  | 6 => 14
  | 7 => 16
  | 8 => 18
  | 9 => 19
  | 10 => 20
  | 11 => 23
  | 12 => 21
  | _ => 0

def w12 : ℕ → ℕ
  | 5 => 8
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 19
  | 11 => 22
  | 12 => 21
  | _ => 0

def w13 : ℕ → ℕ
  | 5 => 8
  | 6 => 11
  | 7 => 12
  | 8 => 15
  | 9 => 17
  | 10 => 19
  | 11 => 21
  | 12 => 17
  | _ => 0

def w14 : ℕ → ℕ
  | 5 => 8
  | 6 => 11
  | 7 => 12
  | 8 => 13
  | 9 => 14
  | 10 => 16
  | 11 => 20
  | 12 => 17
  | _ => 0

def w15 : ℕ → ℕ
  | 5 => 8
  | 6 => 11
  | 7 => 12
  | 8 => 13
  | 9 => 14
  | 10 => 15
  | 11 => 16
  | 12 => 17
  | _ => 0

def price (p q : ℕ) :=
  if p = 11 then w11 q else if p = 12 then w12 q else if p = 13 then w13 q
  else if p = 14 then w14 q else w15 q

def Tests (p : ℕ) (G : Rows) :=
  Uniform 2 G ∧ G.Nonempty ∧ NoLinkReduction 1 G ∧ (pts G).card ≤ 12 ∧
  11 ≤ p ∧ p ≤ 15 ∧ (p < 15 → StableAt p G)

/-- The graph table in Section 9, including the two order-twelve entries from
    the earlier computation. Only finitely many graphs on the fixed carrier. -/
def Weights : Prop :=
  ∀ (p : ℕ) (G : Rows), Tests p G → 5 ≤ (pts G).card ∧ price p (pts G).card ≤ G.card

def Sums (Q : Rows) (d : ℕ) := ∀ A : SetOf, d ≤ (internalEdges Q A).card

/-- The order-twelve table. The other two labels lie outside the graph. -/
def CutBounds : Prop :=
  ∀ Q : Rows, Uniform 2 Q → (pts Q).card = 12 →
    ∀ δ : ℕ, (∀ a ∈ pts Q, δ ≤ deg Q a) →
    (4 ≤ δ → (Sums Q 20 → 50 ≤ Q.card) ∧ (Sums Q 21 → 51 ≤ Q.card) ∧
      (Sums Q 22 → 54 ≤ Q.card) ∧ (Sums Q 23 → 56 ≤ Q.card)) ∧
    (5 ≤ δ → (Sums Q 25 → 60 ≤ Q.card) ∧ (Sums Q 27 → 63 ≤ Q.card) ∧
      (Sums Q 29 → 65 ≤ Q.card))

abbrev orderAt (L : Rows) (x : Point) := (pts (Link x L)).card
abbrev sizeAt (L : Rows) (x : Point) := (Link x L).card

theorem test (i : Inputs21) (a : Costly L) (n : (pts L).card ≤ 13) (u : x ∈ pts L) :
    Tests (min (nup L) 15) (Link x L) := by
  have t := a.eleven i.nine i.tenRemoval
  have z := card_lt_card (link_strict u)
  exact ⟨at_link_size a.sz,point_link u,a.irr.lower a.sz x,by omega,by omega,by omega,
    fun k => by rw [min_eq_left (show nup L ≤ 15 by omega)]; exact a.stable (nine_transfer i.nine) x⟩

theorem entry (i : Inputs21) (d : Weights) (a : Costly L) (n : (pts L).card ≤ 13)
    (u : x ∈ pts L) :
    5 ≤ orderAt L x ∧ orderAt L x ≤ 12 ∧ price (nup L) (orderAt L x) ≤ sizeAt L x := by
  have c := test i a n u
  obtain ⟨t,z⟩ := d _ _ c
  have eq : price (min (nup L) 15) (orderAt L x) = price (nup L) (orderAt L x) := by
    by_cases h : nup L ≤ 15
    · rw [min_eq_left h]
    unfold price
    split_ifs <;> first | rfl | omega
  exact ⟨t,c.2.2.2.1,eq ▸ z⟩

theorem surcharge_table (hp : 11 ≤ p) (b : q ≤ 12) :
    w11 q ≤ price p q + 2*(p-11) := by
  have check : ∀ i : Fin 13,
      w11 i.val ≤ w12 i.val + 2 ∧ w11 i.val ≤ w13 i.val + 4 ∧
      w11 i.val ≤ w14 i.val + 6 ∧ w11 i.val ≤ w15 i.val + 8 := by decide
  obtain ⟨a,c,d,e⟩ := (show w11 q ≤ w12 q + 2 ∧ w11 q ≤ w13 q + 4 ∧
    w11 q ≤ w14 q + 6 ∧ w11 q ≤ w15 q + 8 from check ⟨q,by omega⟩)
  unfold price
  split_ifs <;> omega

end Profile


end Sauer.Links
