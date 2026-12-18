import DirectedRows
import Budget21

/- One pair serves both arrivals from two private replacements with the same tip. -/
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

def portion (v : α) (F M S : Family α) := S.biUnion (block v F M)
def pay (F M S : Family α) := ∑ v ∈ pts F, tau 2 (portion v F M S)

omit [Inhabited α] in
theorem portion_size (sz : Uniform 4 F) : Uniform 3 (portion v F M S) := by
  intro T t
  obtain ⟨_,_,p⟩ := mem_biUnion.mp t
  exact block_size sz _ p

omit [Inhabited α] in
theorem pay_sub (sz : Uniform 4 F) (sub : S ⊆ A ∪ B) :
    pay F M S ≤ pay F M A + pay F M B := by
  unfold pay
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro v _
  apply tau_join (portion_size sz) (portion_size sz)
  intro T t
  obtain ⟨U,u,p⟩ := mem_biUnion.mp t
  rcases mem_union.mp (sub u) with a|b
  · exact mem_union_left _ (mem_biUnion.mpr ⟨U,a,p⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨U,b,p⟩)

omit [Inhabited α] in
theorem pay_trivial (sz : Uniform 4 F) (M S : Family α) :
    pay F M S ≤ ∑ U ∈ S, ∑ v ∈ pts F, tau 2 (block v F M U) := by
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  exact (gather S (block v F M) (fun _ _ => block_size sz)
    (fun _ h => mem_biUnion.mp h)).1

theorem single_recover (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ Singles F M)
    (p : Private M F U P) (t : T ∈ block v F M U) :
    v = namePt P U ∧ T = P.erase v := by
  obtain ⟨a,y⟩ := in_singles.mp u
  obtain ⟨o,w,d⟩ := in_block.mp t
  have eq := card_le_one.mp y.le _ (is_alt.mpr d) _ (is_alt.mpr p)
  have f := private_names m sz a p
  have vP : v ∈ P := eq ▸ mem_insert_self _ _
  exact ⟨p.hit.symm.unique vP o f.intoP f.notU,by rw [←eq,erase_insert w]⟩

theorem pair_pay (m : MaximalSize F M) (sz : Uniform 4 F)
    (u : U ∈ Singles F M) (w : V ∈ Singles F M)
    (p : Private M F U (g U)) (q : Private M F V (g V)) (z : sameTip g U V) :
    pay F M {U,V} ≤ 1 := by
  let a := namePt (g U) U
  have au : a ∈ g U := (private_names m sz (in_singles.mp u).1 p).intoP
  have av : a ∈ g V := by unfold a; rw [z.2]; exact (private_names m sz (in_singles.mp w).1 q).intoP
  have together : Touch ((g U).erase a) ((g V).erase a) :=
    lower_touch (by rw [insert_erase au,insert_erase av];exact z.1)
      (notMem_erase _ _) (notMem_erase _ _)
  obtain ⟨C,c,d,h⟩ := together.common (k:=2) (by rw [card_erase_of_mem au,sz _ p.mem])
  have tx : ∀ v, ∀ T ∈ portion v F M {U,V}, v = a ∧ C ⊆ T := by
    intro v T t
    obtain ⟨W,b,l⟩ := mem_biUnion.mp t
    rcases mem_insert.mp b with rfl|b
    · obtain ⟨e,j⟩ := single_recover m sz u p l
      exact ⟨e,by rwa [j,e]⟩
    rw [mem_singleton.mp b] at l
    obtain ⟨e,j⟩ := single_recover m sz w q l
    have eq : v = a := e.trans z.2.symm
    exact ⟨eq,by rwa [j,eq]⟩
  have r : a ∈ pts F := point_iff.mpr ⟨_,p.mem,au⟩
  have one : ∀ v ∈ pts F, tau 2 (portion v F M {U,V}) ≤ if v = a then 1 else 0 := by
    intro v _
    by_cases e : v = a
    · rw [if_pos e]
      exact tau_le ⟨{C},fun _ y => (mem_singleton.mp y).symm ▸ c,
        fun T t => ⟨C,mem_singleton_self _,(tx v T t).2⟩,le_of_eq (card_singleton _)⟩
    rw [if_neg e]
    exact tau_le ⟨∅,fun _ y => (notMem_empty _ y).elim,
      fun T t => (e (tx v T t).1).elim,le_of_eq card_empty⟩
  exact (sum_le_sum one).trans (by simp [r])

theorem pair_up (m : MaximalSize F M) (sz : Uniform 4 F) (sb : S ⊆ Singles F M)
    (priv : ∀ i ∈ S, Private M F i (g i)) :
    ∃ (ρ : ℕ) (A : Family α), A ⊆ S ∧ A.card + 2*ρ = S.card ∧
      pay F M S + ρ ≤ S.card ∧ (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ sameTip g i j) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases all : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ sameTip g i j
    · refine ⟨0,S,Subset.refl _,by omega,?_,all⟩
      rw [add_zero]
      apply (pay_trivial sz M S).trans
      have one : ∀ U ∈ S, (∑ v ∈ pts F, tau 2 (block v F M U)) ≤ 1 := by
        intro U u
        rw [← (in_singles.mp (sb u)).2]
        exact le_trans (sum_le_sum fun _ _ => tau_card (block_size sz)) (block_count F M U)
      simpa using sum_le_sum one
    push Not at all
    obtain ⟨i,u,j,v,d,z⟩ := all
    let L := (S.erase i).erase j
    have l : L ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have a : L.card + 2 = S.card := by
      unfold L
      rw [card_erase_of_mem (mem_erase.mpr ⟨d.symm,v⟩),card_erase_of_mem u]
      have := one_lt_card.mpr ⟨_,u,_,v,d⟩
      omega
    obtain ⟨ρ,A,inc,b,c,y⟩ := ih L ⟨l,by intro h; have := card_le_card h; omega⟩ (l.trans sb) (fun i r => priv i (l r))
    have cover : S ⊆ L ∪ {i,j} := by
      intro U r
      by_cases eq : U = i
      · simp [eq]
      by_cases eq' : U = j
      · simp [eq']
      exact mem_union_left _ (mem_erase.mpr ⟨eq',mem_erase.mpr ⟨eq,r⟩⟩)
    have p : pay F M S ≤ pay F M L + pay F M {i,j} := pay_sub sz cover
    have q := pair_pay m sz (sb u) (sb v) (priv _ u) (priv _ v) z
    exact ⟨ρ+1,A,inc.trans l,by omega,by omega,y⟩

end Exchange


end Sauer.Links
