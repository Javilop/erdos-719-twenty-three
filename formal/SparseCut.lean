import OneMore

/- A cut with internal degree at most one on both sides. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace PrivateGraph
variable {β : Type*} [DecidableEq β]
variable {A B S : Finset β} {R : β → β → Prop} {x y : β}

def adjacentTo (R : β → β → Prop) (x : β) (A : Finset β) := by
  classical
  exact A.filter (R x)

omit [DecidableEq β] in
theorem in_adj : y ∈ adjacentTo R x A ↔ y ∈ A ∧ R x y := by
  classical
  exact mem_filter

def inward (R : β → β → Prop) (A : Finset β) :=
  ∑ x ∈ A, (adjacentTo R x A).card

theorem inward_insert (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬R a a) (h : x ∉ A) :
    inward R (insert x A) = inward R A + 2 * (adjacentTo R x A).card := by
  classical
  have one : ∀ y ∈ A, (adjacentTo R y (insert x A)).card =
      (adjacentTo R y A).card + if R x y then 1 else 0 := by
    intro y _
    have xy : R y x ↔ R x y := ⟨sym y x,sym x y⟩
    by_cases t : R x y
    · have a : adjacentTo R y (insert x A) = insert x (adjacentTo R y A) := by
        ext z
        simp only [in_adj,mem_insert]
        by_cases g : z = x
        · simp [g,xy,t]
        simp [g]
      rw [a,card_insert_of_notMem (fun i => h (in_adj.mp i).1),if_pos t]
    have a : adjacentTo R y (insert x A) = adjacentTo R y A := by
      ext z
      simp only [in_adj,mem_insert]
      by_cases g : z = x
      · simp [g,xy,t]
      simp [g]
    rw [a,if_neg t,add_zero]
  have atx : adjacentTo R x (insert x A) = adjacentTo R x A := by
    ext z
    by_cases g : z = x
    · simp [in_adj,g,irr]
    simp [in_adj,g]
  unfold inward
  rw [sum_insert h,atx,sum_congr rfl one,sum_add_distrib]
  have q : ∑ y ∈ A, (if R x y then 1 else 0 : ℕ) = (adjacentTo R x A).card := by
    simp only [adjacentTo,card_filter]
  rw [q]
  omega

def Thin (R : β → β → Prop) (A : Finset β) :=
  ∀ x ∈ A, (adjacentTo R x A).card ≤ 1

theorem thin_of_optimal (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬R a a)
    (degree : ∀ a ∈ S, (adjacentTo R a S).card ≤ 3)
    (sub : A ⊆ S) (opt : ∀ B ⊆ S, inward R A + inward R (S \ A) ≤
      inward R B + inward R (S \ B)) : Thin R A := by
  intro x h
  have t := opt (A.erase x) ((erase_subset x A).trans sub)
  have old := inward_insert sym irr (notMem_erase x A)
  rw [insert_erase h] at old
  have new := inward_insert sym irr (show x ∉ S \ A from fun u => (mem_sdiff.mp u).2 h)
  have eq : S \ A.erase x = insert x (S \ A) := by
    ext v
    by_cases g : v = x
    · simp [g,sub h]
    simp [g]
  rw [eq,new,old] at t
  have same : adjacentTo R x (A.erase x) = adjacentTo R x A := by
    ext v
    by_cases g : v = x
    · simp [g,in_adj,irr]
    simp [g,in_adj]
  rw [same] at t
  have sp : adjacentTo R x S = adjacentTo R x A ∪ adjacentTo R x (S \ A) := by
    ext v
    simp only [in_adj,mem_union,mem_sdiff]
    by_cases hv : v ∈ A
    · simp [hv,sub hv]
    simp [hv]
  have d : Disjoint (adjacentTo R x A) (adjacentTo R x (S \ A)) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (in_adj.mp b).1).2 (in_adj.mp a).1
  have bound := degree x (sub h)
  rw [sp,card_union_of_disjoint d] at bound
  omega

theorem thin_half (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬R a a)
    (degree : ∀ a ∈ S, (adjacentTo R a S).card ≤ 3) :
    ∃ A ⊆ S, Thin R A ∧ S.card ≤ 2*A.card := by
  obtain ⟨A,u,t⟩ := S.powerset.exists_min_image (fun A => inward R A + inward R (S \ A))
    ⟨S,mem_powerset.mpr (Subset.refl _)⟩
  have sub := mem_powerset.mp u
  by_cases small : S.card ≤ 2*A.card
  · exact ⟨A,sub,thin_of_optimal sym irr degree sub
      (fun B h => t B (mem_powerset.mpr h)),small⟩
  refine ⟨S \ A,sdiff_subset,thin_of_optimal sym irr degree sdiff_subset ?_,?_⟩
  · intro B h
    rw [Finset.sdiff_sdiff_eq_self sub,add_comm]
    exact t B (mem_powerset.mpr h)
  rw [card_sdiff_of_subset sub]
  omega

end PrivateGraph


end Sauer.Links
