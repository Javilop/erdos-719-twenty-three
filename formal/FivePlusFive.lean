import LowSum

/- Adding one point to a five by five cut. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

def SplitAt (G : Rows) (I : SetOf) (k : ℕ) :=
  ∃ A ⊆ I, A.card = 5 ∧ ∃ B ⊆ I, B.card ≤ k ∧ ∀ T ∈ G,
    T ⊆ A ∨ Disjoint T A ∨ ∃ b ∈ B, b ∈ T

/-- Two exceptional degree tests after adjoining an isolated label when required. -/
def Splits : Prop :=
  ∀ (G : Rows), Tests 11 G → ∀ I : SetOf, I.card = 10 → pts G ⊆ I →
    ((pts G).card = 9 ∧ G.card = 19 ∨ (pts G).card = 10 ∧ G.card ≤ 21) →
    SplitAt G I 2

theorem link_pts (L : Rows) (x : Point) : pts (Link x L) ⊆ (pts L).erase x := by
  intro u y
  obtain ⟨ne,T,t,_,p⟩ := seen_link.mp y
  exact mem_erase.mpr ⟨ne.symm,point_iff.mpr ⟨T,t,p⟩⟩

theorem split_bill (sz : Uniform 3 L) (u : x ∈ pts L) (n : (pts L).card = 11)
    (b : SplitAt (Link x L) ((pts L).erase x) p) : tau 2 L ≤ 20+p := by
  let I := (pts L).erase x
  have t : I.card = 10 := by unfold I; rw [card_erase_of_mem u,n]
  obtain ⟨A,h,c,B,f,g,d⟩ := b
  let J := I \ A
  have j : J.card = 5 := by unfold J; rw [card_sdiff_of_subset h,t,c]
  let K := A.powersetCard 2 ∪ J.powersetCard 2
  let D := B.image fun b => ({x,b} : SetOf)
  have size : K.card ≤ 20 := by
    apply (card_union_le _ _).trans
    rw [card_powersetCard,card_powersetCard,c,j]
    decide
  have sides : ∀ T : SetOf, T.card = 2 → T ⊆ I → (T ⊆ A ∨ Disjoint T A) → T ∈ K := by
    intro T a w z
    rcases z with l|l
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨l,a⟩)
    exact mem_union_right _ (mem_powersetCard.mpr
      ⟨fun _ y => mem_sdiff.mpr ⟨w y,disjoint_left.mp l y⟩,a⟩)
  apply tau_le
  refine ⟨K ∪ D,?_,?_,(card_union_le _ _).trans
    (Nat.add_le_add size (card_image_le.trans g))⟩
  · intro E z
    rcases mem_union.mp z with y|y
    · exact (mem_union.mp y).elim (fun w => (mem_powersetCard.mp w).2)
        (fun w => (mem_powersetCard.mp w).2)
    obtain ⟨a,i,rfl⟩ := mem_image.mp y
    have ne := (mem_erase.mp (f i)).1
    simp [ne.symm]
  intro T q
  by_cases y : x ∈ T
  · have l : T.erase x ∈ Link x L := at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase y]⟩
    have z := at_link_size sz _ l
    have r : T.erase x ⊆ I := (inside_pts _ l).trans (link_pts L x)
    rcases d _ l with a|a|⟨b,i,k⟩
    · exact ⟨_,mem_union_left _ (sides _ z r (.inl a)),erase_subset _ _⟩
    · exact ⟨_,mem_union_left _ (sides _ z r (.inr a)),erase_subset _ _⟩
    exact ⟨{x,b},mem_union_right _ (mem_image_of_mem _ i),
      insert_subset y (singleton_subset_iff.mpr (mem_erase.mp k).2)⟩
  obtain ⟨P,r,e,g⟩ := triple_split (sz T q) A
  have f : P ⊆ I := fun _ h => mem_erase.mpr
    ⟨fun eq => y (eq ▸ e h),inside_pts _ q (e h)⟩
  exact ⟨_,mem_union_left _ (sides P r f (g.imp_right fun h =>
    disjoint_left.mpr fun _ w => (mem_sdiff.mp (h w)).2)),e⟩

theorem cheap_vertex (ins : pts G ⊆ I) (n : I.card = 10)
    (v : y ∈ I) (small : deg G y ≤ 4) : SplitAt G I 4 := by
  have sub : insert y (adj G y) ⊆ I := insert_subset v
    ((adj_sub (fun _ z => (inside_pts _ z).trans ins) y).trans (erase_subset _ _))
  have b : (insert y (adj G y)).card ≤ 5 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right small 1)
  obtain ⟨A,s,a,d⟩ := exists_subsuperset_card_eq sub b (by omega : 5 ≤ I.card)
  have h := s (mem_insert_self _ _)
  refine ⟨A,a,d,A.erase y,(erase_subset _ _).trans a,by rw [card_erase_of_mem h,d],?_⟩
  intro T t
  by_cases ty : y ∈ T
  · left
    intro z f
    by_cases ne : z = y
    · exact ne.symm ▸ h
    exact s (mem_insert_of_mem (show z ∈ adj G y from seen_link.mpr ⟨Ne.symm ne,T,t,ty,f⟩))
  by_cases z : Disjoint T A
  · exact .inr (.inl z)
  obtain ⟨x,m,w⟩ := not_disjoint_iff.mp z
  exact .inr (.inr ⟨x,mem_erase.mpr ⟨fun a => ty (a ▸ m),w⟩,m⟩)

end Profile


end Sauer.Links
