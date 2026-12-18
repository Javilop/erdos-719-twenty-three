import Flexible

/- The second paid face prevents an uncovered set witnessing a directed conflict. -/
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

theorem prices_for_one (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (p : Private M F U (g U)) (W : Finset α) :
    ∃ D : Family α, Uniform 3 D ∧ D.card ≤ 3 ∧ Pays D U ∧
      ∀ T, Place F M T → U ∈ contacts M T → ¬Pays D T →
        optionsFor F M T U (g U) ∧ (Conflict F M g U W → namePt U T ≠ namePt (g W) W) := by
  let a := namePt U (g U)
  let v := namePt (g U) U
  have f : Move U (g U) a v := private_names m sz u p
  have au := f.fromU
  have some : ∃ b ∈ U.erase a, Conflict F M g U W → b = namePt (g W) W := by
    by_cases q : Conflict F M g U W
    · exact ⟨_,q.shared.1,fun _ => rfl⟩
    obtain ⟨b,t⟩ := card_pos.mp
      (show 0 < (U.erase a).card by rw [card_erase_of_mem au,sz _ (m.1 u)];decide)
    exact ⟨b,t,fun i => (q i).elim⟩
  obtain ⟨b,bm,op⟩ := some
  obtain ⟨diff',bu⟩ := mem_erase.mp bm
  have diff := Ne.symm diff'
  have av : a ≠ v := fun h => f.notU (h ▸ au)
  have bv : b ≠ v := fun h => f.notU (h ▸ bu)
  let D : Family α := {U.erase a,U.erase b,{a,b,v}}
  have da : U.erase a ∈ D := by simp [D]
  have db : U.erase b ∈ D := by simp [D]
  have dv : ({a,b,v} : Finset α) ∈ D := by simp [D]
  refine ⟨D,?_,?_,⟨_,da,erase_subset _ _⟩,?_⟩
  · intro E e
    simp only [D,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · rw [card_erase_of_mem au,sz _ (m.1 u)]
    · rw [card_erase_of_mem bu,sz _ (m.1 u)]
    simp [diff,av,bv]
  · have l := card_insert_le (U.erase a) ({U.erase b,{a,b,v}} : Family α)
    have j := card_insert_le (U.erase b) ({{a,b,v}} : Family α)
    rw [card_singleton] at j
    unfold D
    omega
  intro T z r no
  have h := (z.row r).rev
  have na : namePt U T ≠ a := by
    intro eq
    exact no ⟨_,da,h.hit.side au (eq ▸ h.notP)⟩
  have nb : namePt U T ≠ b := by
    intro eq
    exact no ⟨_,db,h.hit.side bu (eq ▸ h.notP)⟩
  have nv : namePt T U ≠ v := by
    intro eq
    apply no
    exact ⟨_,dv,insert_subset (h.hit.keep h.fromU h.notP au (Ne.symm na))
      (insert_subset (h.hit.keep h.fromU h.notP bu (Ne.symm nb))
      (singleton_subset_iff.mpr (eq ▸ h.intoP)))⟩
  refine ⟨⟨p,fun j => (h.share f j).elim na nv⟩,fun i => ?_⟩
  rw [←op i]
  exact nb

def Singles (F M : Family α) := M.filter fun U => (alts F M U).card = 1

omit [Inhabited α] in
theorem in_singles : U ∈ Singles F M ↔ U ∈ M ∧ (alts F M U).card = 1 := mem_filter

theorem credit (m : MaximalSize F M) (sz : Uniform 4 F) (sb : B ⊆ Singles F M)
    (priv : ∀ i ∈ B, Private M F i (g i))
    (no : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬sameTip g i j)
    (orient : Directed (Conflict F M g) B) :
    tau 3 F + 3*longs F M + B.card ≤ 4*M.card := by
  classical
  obtain ⟨f,ok⟩ := orient
  let charge := fun U => 3*long F M U + if U ∈ B then 1 else 0
  have sub : B ⊆ M := sb.trans (filter_subset _ M)
  have prices : ∀ i ∈ M, ∃ D : Family α, Uniform 3 D ∧
      D.card + charge i ≤ 4 ∧ Pays D i ∧
      ∀ T, Place F M T → i ∈ contacts M T → ¬Pays D T →
        ((i ∈ B → optionsFor F M T i (g i) ∧
             (Conflict F M g i (f i) → namePt i T ≠ namePt (g (f i)) (f i))) ∧
        (i ∉ B → Room (optionsFor F M T) i)) := by
    intro i u
    by_cases z : i ∈ B
    · have h := (in_singles.mp (sb z)).2
      obtain ⟨D,a,k,p,l⟩ := prices_for_one (g:=g) m sz u (priv _ z) (f i)
      refine ⟨D,a,?_,p,fun _ w y t => ⟨fun _ => l _ w y t,fun q => (q z).elim⟩⟩
      simp only [charge,long,h,if_pos z]
      split_ifs <;> omega
    obtain ⟨D,a,k,p,l⟩ := long_buy m sz u
    exact ⟨D,a,by simpa [charge,z] using k,p,
      fun _ w y t => ⟨fun q => (z q).elim,fun _ => l _ w y t⟩⟩
  choose! K kh ks kr ko using prices
  let C := M.biUnion K
  have inc : ∀ i ∈ M, K i ⊆ C := fun _ h => subset_biUnion_of_mem K h
  have ct : tau 3 F ≤ ∑ i ∈ M, (K i).card := by
    apply tau_le
    refine ⟨C,?_,?_,card_biUnion_le⟩
    · intro E x
      obtain ⟨i,y,k⟩ := mem_biUnion.mp x
      exact kh _ y _ k
    intro T t
    by_contra fail
    have n : T ∉ M := fun y => fail ((kr _ y).mono (inc _ y))
    have z : Place F M T := ⟨m,sz,t,n⟩
    have row := fun (i : Finset α) (y : i ∈ contacts M T) =>
      ko i (in_contact.mp y).1 T z y (fun h => fail (h.mono (inc _ (in_contact.mp y).1)))
    apply z.impossible
    suffices clear : ∀ i ∈ contacts M T, i ∈ B → ∀ j ∈ contacts M T, j ∈ B →
        i ≠ j → ¬Touch (g i) (g j) by
      obtain ⟨w,a,_,d⟩ := fill_in (B:=B) z.four z.law
        (fun i y p => ((row i y).1 p).1) clear (fun i y => (row i y).2)
      exact ⟨w,a,d⟩
    intro i u ib j v jb neq adj
    have diff : namePt (g i) i ≠ namePt (g j) j := fun e => no _ ib _ jb neq ⟨adj,e⟩
    obtain ⟨pi,ci⟩ := (row i u).1 ib
    obtain ⟨pj,cj⟩ := (row j v).1 jb
    have g1 : Conflict F M g i j := ⟨neq,adj,diff,T,z,u,v,pi,pj⟩
    obtain ⟨_,x,y⟩ := (z.conflict u v neq pi pj adj).resolve_left (fun v => diff v.1)
    rcases ok _ ib _ jb g1 with a|b
    · rw [a] at ci
      exact ci g1 y.symm
    rw [b] at cj
    exact cj g1.rev x.symm
  have a := sum_le_sum ks
  have q : M.filter (fun i => i ∈ B) = B := by ext i; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h => sub h
  have t : (∑ i ∈ M, charge i) = 3*longs F M + B.card := by
    unfold charge longs
    rw [sum_add_distrib,←mul_sum,←card_filter,q]
  rw [sum_add_distrib,t,sum_const,smul_eq_mul] at a
  omega

end Exchange


end Sauer.Links
