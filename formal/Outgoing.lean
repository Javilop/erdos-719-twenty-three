import SparseCut

/- One additional vertex can be accommodated with one outgoing choice per vertex. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace PrivateGraph
variable {β : Type*} [DecidableEq β]
variable {A B S : Finset β} {R : β → β → Prop} {x y : β}

def Directed (R : β → β → Prop) (A : Finset β) :=
  ∃ f : β → β, ∀ a ∈ A, ∀ b ∈ A, R a b → f a = b ∨ f b = a

omit [DecidableEq β] in
theorem Thin.mate (h : Thin R A) :
    ∃ f : β → β, ∀ a ∈ A, ∀ b ∈ A, R a b → f a = b := by
  classical
  have one : ∀ a : β, ∃ d, a ∈ A → ∀ b ∈ A, R a b → d = b := by
    intro a
    by_cases q : ∃ b ∈ A, R a b
    · obtain ⟨b,y,e⟩ := q
      exact ⟨b,fun u _ z w =>
        card_le_one.mp (h a u) _ (in_adj.mpr ⟨y,e⟩) _ (in_adj.mpr ⟨z,w⟩)⟩
    exact ⟨a,fun _ b y t => (q ⟨b,y,t⟩).elim⟩
  choose f hf using one
  exact ⟨f,hf⟩

omit [DecidableEq β] in
theorem Thin.directed (h : Thin R A) : Directed R A := by
  obtain ⟨f,g⟩ := h.mate
  exact ⟨f,fun a u b v t => Or.inl (g a u b v t)⟩

theorem Thin.pivot (h : Thin R A) (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬R a a)
    (dx : (adjacentTo R x S).card ≤ 3) (sub : A ⊆ S) :
    ∃ i, ∀ a ∈ A, ∀ b ∈ A, R a b → R x a → R x b → i = a ∨ i = b := by
  by_cases q : ∃ a ∈ A, ∃ b ∈ A, R a b ∧ R x a ∧ R x b
  · obtain ⟨i,u,j,v,e,f,g⟩ := q
    refine ⟨i,?_⟩
    intro a y b z ab xa xb
    obtain ⟨t,m⟩ := h.mate
    by_contra! no
    have ij : i ≠ j := by rintro rfl; exact irr i e
    have diff : a ≠ b := by rintro rfl; exact irr a ab
    have ja : j ≠ a := by
      rintro rfl
      exact no.2 ((m j v i u (sym _ _ e)).symm.trans (m j v b z ab))
    have jb : j ≠ b := by
      rintro rfl
      exact no.1 ((m j v i u (sym _ _ e)).symm.trans (m j v a y (sym _ _ ab)))
    have inside : ({i,j,a,b} : Finset β) ⊆ adjacentTo R x S :=
      insert_subset (in_adj.mpr ⟨sub u,f⟩)
        (insert_subset (in_adj.mpr ⟨sub v,g⟩)
          (insert_subset (in_adj.mpr ⟨sub y,xa⟩) (singleton_subset_iff.mpr (in_adj.mpr ⟨sub z,xb⟩))))
    have l := (card_le_card inside).trans dx
    simp [ij,ja,jb,no.1,no.2,diff] at l
  exact ⟨x,fun a y b z e f g => (q ⟨a,y,b,z,e,f,g⟩).elim⟩

theorem Thin.extra (h : Thin R A) (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬R a a)
    (dx : (adjacentTo R x S).card ≤ 3) (sub : A ⊆ S) (out : x ∉ A) :
    Directed R (insert x A) := by
  classical
  obtain ⟨i,g⟩ := h.pivot sym irr dx sub
  obtain ⟨t,m⟩ := h.mate
  let f := fun a => if a = x then i else if R x a ∧ i ≠ a then x else t a
  have atx : f x = i := by simp [f]
  have two : ∀ a ∈ A, R x a → f x = a ∨ f a = x := by
    intro a u r
    by_cases ia : i = a
    · exact .inl (atx.trans ia)
    right
    have d : a ≠ x := fun e => out (e ▸ u)
    simp [f,d,r,ia]
  refine ⟨f,?_⟩
  intro a u b v ab
  rcases mem_insert.mp u with rfl|hu
  · rcases mem_insert.mp v with rfl|hv
    · exact (irr _ ab).elim
    exact two _ hv ab
  rcases mem_insert.mp v with rfl|hv
  · exact (two _ hu (sym _ _ ab)).symm
  have da : a ≠ x := fun e => out (e ▸ hu)
  have db : b ≠ x := fun e => out (e ▸ hv)
  by_cases p : R x a ∧ i ≠ a
  · have no : ¬(R x b ∧ i ≠ b) := fun q =>
      (g a hu b hv ab p.1 q.1).elim p.2 q.2
    exact .inr (by simp only [f,if_neg db,if_neg no]; exact m b hv a hu (sym _ _ ab))
  exact .inl (by simp only [f,if_neg da,if_neg p]; exact m a hu b hv ab)

theorem direct_many (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬R a a)
    (degree : ∀ a ∈ S, (adjacentTo R a S).card ≤ 3) :
    ∃ B ⊆ S, Directed R B ∧ (S.card ≤ B.card ∨ S.card + 2 ≤ 2*B.card) := by
  obtain ⟨A,sub,h,price⟩ := thin_half sym irr degree
  by_cases all : S ⊆ A
  · exact ⟨A,sub,h.directed,Or.inl (card_le_card all)⟩
  obtain ⟨x,u,v⟩ := not_subset.mp all
  refine ⟨insert x A,insert_subset u sub,h.extra sym irr (degree x u) sub v,.inr ?_⟩
  rw [card_insert_of_notMem v]
  omega

end PrivateGraph


end Sauer.Links
