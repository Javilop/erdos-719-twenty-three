import Blocks23

/- Spare choices in a book can be filled after fixing the single replacements. -/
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

def Room (A : Menu α) (U : Finset α) :=
  ∃ D : Family α, 4 ≤ D.card ∧ ∀ P ∈ D, A U P

omit [Inhabited α] in
theorem fill_in {A : Menu α} (small : S.card ≤ 4) (law : ChoiceLaw S A)
    (fixed : ∀ i ∈ S, i ∈ B → A i (g i))
    (no : ∀ i ∈ S, i ∈ B → ∀ j ∈ S, j ∈ B → i ≠ j → ¬ Touch (g i) (g j))
    (free : ∀ i ∈ S, i ∉ B → Room A i) :
    ∃ f : Finset α → Finset α, (∀ a ∈ S, A a (f a)) ∧ (∀ a ∈ S, a ∈ B → f a = g a) ∧
       ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬Touch (f a) (f b) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases sub : S ⊆ B
    · exact ⟨g,fun a u => fixed a u (sub u),fun _ _ _ => rfl,
        fun a u b v => no a u (sub u) b v (sub v)⟩
    obtain ⟨a,u,e⟩ := not_subset.mp sub
    have d := erase_ssubset u
    have sz := card_lt_card d
    obtain ⟨f,h,c,k⟩ := ih (S.erase a) d (by omega) (law.sub d.1 (fun _ _ t => t))
      (fun i r => fixed i (d.1 r)) (fun i r l j t => no i (d.1 r) l j (d.1 t))
      (fun i r => free i (d.1 r))
    obtain ⟨D,s,b⟩ := free a u e
    have spare : ∃ p ∈ D, ∀ j ∈ S.erase a, ¬Touch p (f j) := by
      by_contra! bad
      choose! t z adj using bad
      have count : D.card ≤ (S.erase a).card := by
        apply card_le_card_of_injOn t (fun p y => z p y)
        intro p i q j eq
        obtain ⟨nd,v⟩ := mem_erase.mp (z p i)
        exact law.single _ v _ u nd _ (h _ (z p i)) _ _ (b _ i) (b _ j)
          (adj p i).symm (by rw [eq]; exact (adj q j).symm)
      omega
    obtain ⟨p,y,z⟩ := spare
    let l := fun i => if i = a then p else f i
    refine ⟨l,?_,?_,?_⟩
    · intro i r
      by_cases eq : i = a
      · simpa [l,eq] using b p y
      simpa [l,eq] using h i (mem_erase.mpr ⟨eq,r⟩)
    · intro i r w
      have eq : i ≠ a := fun x => e (x ▸ w)
      simpa [l,eq] using c i (mem_erase.mpr ⟨eq,r⟩) w
    intro i r j w ne
    by_cases x : i = a
    · subst i
      simpa [l,ne.symm] using z j (mem_erase.mpr ⟨ne.symm,w⟩)
    by_cases y : j = a
    · subst j
      simp only [l,if_neg x,if_pos rfl]
      exact fun q => z _ (mem_erase.mpr ⟨x,r⟩) q.symm
    simpa [l,x,y] using k _ (mem_erase.mpr ⟨x,r⟩) _ (mem_erase.mpr ⟨y,w⟩) ne

def long (F M : Family α) (U : Finset α) : ℕ :=
  if 5 ≤ (alts F M U).card ∧ (marks M F U).card ≤ 1 then 1 else 0

def longs (F M : Family α) := ∑ U ∈ M, long F M U

omit [Inhabited α] in
theorem long_le : long F M U ≤ book F M U := by
  unfold long book
  split_ifs <;> omega

theorem long_buy (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M) :
    ∃ D : Family α, Uniform 3 D ∧ D.card + 3*long F M U ≤ 4 ∧ Pays D U ∧
      ∀ T, Place F M T → U ∈ contacts M T → ¬Pays D T → Room (optionsFor F M T) U := by
  unfold long
  split
  case isFalse =>
    have e := sz U (m.1 u)
    exact ⟨faces U,face_card e,by have h : (faces U).card ≤ 4 := card_image_le.trans e.le; omega,face_buys (r:=3) e (self_touch _),
        fun _ _ h n => (n (face_buys (r:=3) e (in_contact.mp h).2)).elim⟩
  case isTrue h =>
    obtain ⟨many,few⟩ := h
    obtain ⟨P,p⟩ := card_pos.mp (show 0 < (alts F M U).card by omega)
    obtain ⟨a,ma,_,_⟩ := private_swap m sz u (is_alt.mp p)
    have au := mark_sub ma
    refine ⟨{U.erase a},?_,by simp,⟨_,mem_singleton_self _,erase_subset _ _⟩,?_⟩
    · intro E e
      rw [mem_singleton.mp e,card_erase_of_mem au,sz _ (m.1 u)]
    intro T z r no
    have h := (z.row r).rev
    have na : namePt U T ≠ a := fun e => no ⟨_,mem_singleton_self _,h.hit.side au (e ▸ h.notP)⟩
    let R := insert (namePt T U) (U.erase a)
    have ok : ∀ Q ∈ (alts F M U).erase R, optionsFor F M T U Q := by
      intro Q q
      obtain ⟨out,b⟩ := mem_erase.mp q
      have d := is_alt.mp b
      have aq : a ∉ Q := by
        obtain ⟨x,mx,n,_⟩ := private_swap m sz u d
        rwa [←card_le_one.mp few x mx a ma]
      obtain ⟨w,g⟩ := private_form m sz u d au aq
      refine ⟨d,fun j => out ?_⟩
      rw [g.expand,←(h.share g j).resolve_left na]
    refine ⟨(alts F M U).erase R,?_,ok⟩
    by_cases t : R ∈ alts F M U
    · rw [card_erase_of_mem t];omega
    rw [erase_eq_of_notMem t];omega

end Exchange


end Sauer.Links
