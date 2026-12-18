import Outgoing

/- The two types of contact between chosen private replacements. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Exchange
open PrivateGraph
variable [Inhabited α]
variable {A B S : Family α} {V W : Finset α} {g : Finset α → Finset α}

def sameTip (g : Finset α → Finset α) (U V : Finset α) :=
  Touch (g U) (g V) ∧ namePt (g U) U = namePt (g V) V

def Conflict (F M : Family α) (g : Finset α → Finset α) (U V : Finset α) :=
  U ≠ V ∧ Touch (g U) (g V) ∧ namePt (g U) U ≠ namePt (g V) V ∧
  ∃ T, Place F M T ∧ U ∈ contacts M T ∧ V ∈ contacts M T ∧
    optionsFor F M T U (g U) ∧ optionsFor F M T V (g V)

theorem Conflict.rev (z : Conflict F M g U V) : Conflict F M g V U := by
  obtain ⟨d,h,q,T,w,u,v,s,t⟩ := z
  exact ⟨d.symm,h.symm,q.symm,T,w,v,u,t,s⟩

theorem private_names (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (p : Private M F U P) : Move U P (namePt U P) (namePt P U) :=
  naming (by rw [sz _ (m.1 u),sz _ p.mem]) (fun e => p.out (e ▸ u)) p.hit

theorem Conflict.shared (z : Conflict F M g U V) :
    namePt (g V) V ∈ U.erase (namePt U (g U)) ∧
    namePt U (g U) ∈ V ∧ namePt (g U) U ∈ V ∧
    ∃ x ∈ U.erase (namePt U (g U)), x ∈ V := by
  obtain ⟨d,h,q,T,w,u,v,s,t⟩ := z
  obtain ⟨e,j,k⟩ := (w.conflict u v d s t h).resolve_left (fun t => q t.1)
  have f := w.shape u s
  have b := w.shape v t
  refine ⟨mem_erase.mpr ⟨?_,?_⟩,?_,?_,?_⟩
  · rw [k]
    exact f.cross.1.symm
  · rw [k]
    exact f.row.intoP
  · rw [e]
    exact b.alt.fromU
  · rw [j]
    exact b.row.intoP
  have eq := w.sz T w.t
  have lower : 0 < (((T.erase (namePt T U)).erase (namePt T V)).erase
      (namePt U (g U))).card := by
    have c : ∀ (X : Finset α) (a : α), X.card ≤ (X.erase a).card + 1 := by
      intro X a
      by_cases i : a ∈ X
      · rw [card_erase_of_mem i]; omega
      rw [erase_eq_of_notMem i]
      omega
    have e₁ := c T (namePt T U)
    have e₂ := c (T.erase (namePt T U)) (namePt T V)
    have e₃ := c ((T.erase (namePt T U)).erase (namePt T V)) (namePt U (g U))
    omega
  obtain ⟨x,hx⟩ := card_pos.mp lower
  obtain ⟨ne,y⟩ := mem_erase.mp hx
  obtain ⟨nv,z⟩ := mem_erase.mp y
  obtain ⟨nu,mx⟩ := mem_erase.mp z
  exact ⟨x,mem_erase.mpr ⟨ne,f.row.mem.mpr (.inr ⟨mx,nu⟩)⟩,b.row.mem.mpr (.inr ⟨mx,nv⟩)⟩

theorem degree_three (m : MaximalSize F M) (sz : Uniform 4 F)
    (sub : S ⊆ M) (priv : ∀ U ∈ S, Private M F U (g U)) (u : U ∈ S) :
    (adjacentTo (Conflict F M g) U S).card ≤ 3 := by
  let L := adjacentTo (Conflict F M g) U S
  let c := namePt U (g U)
  let a := namePt (g U) U
  have mv := private_names m sz (sub u) (priv U u)
  have cU : c ∈ U := mv.fromU
  have aU : a ∉ U := mv.notU
  have cross : ∀ V ∈ L, ∃ x ∈ U.erase c, x ∈ V :=
    fun _ y => (in_adj.mp y).2.shared.2.2.2
  choose! f h k using cross
  have n : (U.erase c).card = 3 := by rw [card_erase_of_mem cU,sz _ (m.1 (sub u))]
  rw [←n]
  apply card_le_card_of_injOn f (fun _ x => h _ x)
  intro V v W w t
  have xv := mem_erase.mp (h V v)
  have p := (in_adj.mp v).2.shared
  have q := (in_adj.mp w).2.shared
  have ac : a ≠ c := fun r => aU (r ▸ cU)
  have ax : a ≠ f V := fun r => aU (r ▸ xv.2)
  have vu := sub (in_adj.mp v).1
  have wu := sub (in_adj.mp w).1
  apply m.2.1 V vu W wu
  apply touching_face (C:={a,c,f V}) (by rw [sz _ (m.1 vu),sz _ (m.1 wu)])
  · simp [sz _ (m.1 vu),ac,ax,Ne.symm xv.1]
  · exact insert_subset p.2.2.1 (insert_subset p.2.1 (singleton_subset_iff.mpr (k V v)))
  exact insert_subset q.2.2.1 (insert_subset q.2.1 (singleton_subset_iff.mpr (t.symm ▸ k W w)))

end Exchange


end Sauer.Links
