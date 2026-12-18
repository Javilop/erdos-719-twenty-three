import OrderEleven

/- Structural consequences of two disjoint five-cliques with at most one bridge. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

/-- Two colour classes, with four same-colour neighbours and at most one bridge. -/
structure TwinFive (G : Rows) (c : Point → Bool) (D : Rows) : Prop where
  few : D.card ≤ 1
  tight : G.card = 20 → D = ∅
  four : ∀ a ∈ pts G, ((adj G a).filter (fun b => c b = c a)).card = 4
  all : ∀ a ∈ pts G, ∀ b ∈ pts G, a ≠ b → c a = c b → b ∈ adj G a
  bridge : ∀ a ∈ pts G, ∀ b ∈ adj G a, c a ≠ c b → ({a,b} : SetOf) ∈ D

def Clusters : Prop :=
  ∀ G : Rows, Tests 11 G → (pts G).card = 10 → G.card ≤ 21 → ∃ c D, TwinFive G c D

variable {c : Point → Bool} {D : Rows}

theorem TwinFive.inside (a : TwinFive G c D) (t : G.card = 20) (u : x ∈ pts G)
    {b : Point} (h : b ∈ adj G x) : c x = c b := by
  by_contra e
  have s := a.bridge x u b h e
  rw [a.tight t] at s
  exact notMem_empty _ s

theorem TwinFive.exact_degree (a : TwinFive G c D) (t : G.card = 20) (u : x ∈ pts G) :
    (adj G x).card = 4 := by
  have eq : ((adj G x).filter (fun b => c b = c x)) = adj G x := by
    ext b
    exact mem_filter.trans ⟨And.left,fun h => ⟨h,(a.inside t u h).symm⟩⟩
  rw [←a.four x u,eq]

theorem TwinFive.no_common (a : TwinFive G c D) (t : G.card = 20) (u : x ∈ pts G)
    (v : y ∈ pts G) (d : x ≠ y) (avoid : y ∉ adj G x) : Disjoint (adj G x) (adj G y) :=
  disjoint_left.mpr fun _ p q =>
    avoid (a.all x u y v d ((a.inside t u p).trans (a.inside t v q).symm))

theorem TwinFive.both (a : TwinFive G c D) (u : x ∈ pts G) (v : y ∈ pts G)
    (d : x ≠ y) (s : I ⊆ adj G x) (r : J ⊆ adj G y)
    (out : y ∉ I) (out' : x ∉ J) (i : I.card = 4) (j : J.card = 4) :
    (I ∩ J).card ≤ 1 := by
  have one : ∀ b ∈ I ∩ J, ∃ Q ∈ D, b ∈ Q ∧ Q ⊆ insert b {x,y} := by
    have find : ∀ x ∈ pts G, ∀ y ∈ pts G, x ≠ y → c x = c y →
        ∀ K ⊆ adj G x, y ∉ K → K.card = 4 → ∃ b ∈ K, c x ≠ c b := by
      intro z w l m e f K k n g
      by_contra! h
      have sub : K ⊆ (adj G z).filter (fun b => c b = c z) :=
        fun _ b => mem_filter.mpr ⟨k b,(h _ b).symm⟩
      have eq := eq_of_subset_of_card_le sub (by rw [a.four z w,g])
      rw [eq] at n
      exact n (mem_filter.mpr ⟨a.all z w l m e f,f.symm⟩)
    have ne : c x ≠ c y := by
      intro e
      obtain ⟨b,h,k⟩ := find x u y v d e I s out i
      obtain ⟨b',h',k'⟩ := find y v x u d.symm e.symm J r out' j
      have eq := card_le_one.mp a.few _ (a.bridge x u b (s h) k) _ (a.bridge y v b' (r h') k')
      have z : x ∈ ({y,b'} : SetOf) := eq ▸ mem_insert_self _ _
      exact out' ((mem_singleton.mp ((mem_insert.mp z).resolve_left d)).symm ▸ h')
    intro b t
    obtain ⟨l,m⟩ := mem_inter.mp t
    by_cases q : c x = c b
    · have h : c y ≠ c b := fun e => ne (q.trans e.symm)
      exact ⟨{y,b},a.bridge y v b (r m) h,by simp,
        insert_subset (by simp) (singleton_subset_iff.mpr (by simp))⟩
    exact ⟨{x,b},a.bridge x u b (s l) q,by simp,
      insert_subset (by simp) (singleton_subset_iff.mpr (by simp))⟩
  apply card_le_one.mpr
  intro b h b' k
  obtain ⟨Q,p,g,_⟩ := one b h
  obtain ⟨Q',p',_,n⟩ := one b' k
  have m := n ((card_le_one.mp a.few _ p _ p') ▸ g)
  rcases mem_insert.mp m with t|t
  · exact t
  rcases mem_insert.mp t with w|w
  · exact (out' (w ▸ (mem_inter.mp h).2)).elim
  exact (out ((mem_singleton.mp w) ▸ (mem_inter.mp h).1)).elim

end Profile


end Sauer.Links
