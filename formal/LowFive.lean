import TwoFives

/- A degree-five vertex determines the entire local clique. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Profile
open GreedyCut
variable {G A L X Y : Rows} {Z I J : SetOf} {x y : Point} {p q e g : ℕ}

theorem adj_shadow (L : Rows) (u : Point) :
    adj (shadow L) u = pts (Link u L) := by
  ext x
  rw [mem_adj (uniform_shadow L),seen_link]
  constructor
  · rintro ⟨d,a⟩
    obtain ⟨T,t,e,_⟩ := mem_shadow.mp a
    exact ⟨d,T,t,e (mem_insert_self _ _),e (by simp)⟩
  rintro ⟨d,T,t,a,b⟩
  exact ⟨d,mem_shadow.mpr ⟨T,t,insert_subset a (singleton_subset_iff.mpr b),
    by simp [d]⟩⟩

theorem rev_adj {Q : Rows} (h : x ∈ adj Q y) : y ∈ adj Q x := by
  obtain ⟨d,T,t,a,b⟩ := seen_link.mp h
  exact seen_link.mpr ⟨d.symm,T,t,b,a⟩

theorem in_pts {Q : Rows} (h : x ∈ adj Q y) : x ∈ pts Q :=
  (mem_erase.mp (link_pts Q y h)).2

structure ShortCase (L : Rows) : Prop where
  costly : Costly L
  order : (pts L).card = 12
  value : nup L = 11
  prior : Inputs21
  weights : Weights
  groups : Clusters

theorem ShortCase.double (a : ShortCase L) (u : x ∈ pts L) (n : deg (shadow L) x = 10)
    (g : sizeAt L x ≤ 21) : ∃ c D, TwinFive (Link x L) c D := by
  have t := test a.prior a.costly (a.order.le.trans (by decide)) u
  rw [a.value,show min 11 15 = 11 by decide] at t
  rw [shadow_degree] at n
  exact a.groups _ t n g

theorem ShortCase.full (a : ShortCase L) (u : x ∈ pts L) (n : deg (shadow L) x = 5) :
    Link x L = (adj (shadow L) x).powersetCard 2 := by
  have h := (entry a.prior a.weights a.costly (a.order.le.trans (by decide)) u).2.2
  rw [shadow_degree] at n
  rw [a.value,n] at h
  rw [adj_shadow]
  apply eq_of_subset_of_card_le
  · intro E t
    exact mem_powersetCard.mpr ⟨inside_pts _ t,at_link_size a.costly.sz _ t⟩
  rw [card_powersetCard,show (pts (Link x L)).card = 5 from n]
  exact h

theorem ShortCase.adj_low (a : ShortCase L) (u : x ∈ pts L) (n : deg (shadow L) x = 5)
    (b : y ∈ adj (shadow L) x) :
    adj (Link y L) x = (adj (shadow L) x).erase y := by
  have g : Uniform 2 (Link x L) := at_link_size a.costly.sz
  rw [show adj (Link y L) x = adj (Link x L) y from congrArg pts (swap_link L x y)]
  ext z
  rw [mem_adj g,a.full u n,mem_powersetCard,mem_erase]
  constructor
  · rintro ⟨diff,l,_⟩
    exact ⟨diff.symm,l (by simp)⟩
  rintro ⟨d,v⟩
  exact ⟨d.symm,insert_subset b (singleton_subset_iff.mpr v),by simp [Ne.symm d]⟩

theorem ShortCase.clique (a : ShortCase L) (u : x ∈ pts L) (n : deg (shadow L) x = 5)
    (b : y ∈ adj (shadow L) x) {z : Point} (m : z ∈ adj (shadow L) x) (d : y ≠ z) :
    z ∈ adj (shadow L) y := by
  rw [adj_shadow]
  have r : z ∈ adj (Link y L) x := by rw [a.adj_low u n b]; exact mem_erase.mpr ⟨d.symm,m⟩
  exact in_pts r

def Outside (Q : Rows) (u : Point) := ((pts Q).erase u) \ adj Q u

variable {u : Point}

theorem ShortCase.external (a : ShortCase L) (b : u ∈ pts L)
    (d : deg (shadow L) u = 5) (m : x ∈ adj (shadow L) u)
    (e : deg (shadow L) x = 10) (t : sizeAt L x = 20)
    (r : y ∈ Outside (shadow L) u) (n : x ∈ adj (shadow L) y) :
    adj (Link y L) x ⊆ (Outside (shadow L) u).erase y ∧
      (adj (Link y L) x).card = 4 := by
  have xu := rev_adj m
  have xy := rev_adj n
  have xl := in_pts m
  rw [shadow_order a.costly.sz] at xl
  obtain ⟨c,D,k⟩ := a.double xl e (by omega)
  rw [adj_shadow] at xu xy
  obtain ⟨l,j⟩ := mem_sdiff.mp r
  have ne := (mem_erase.mp l).1
  have g : y ∉ adj (Link x L) u := by
    rw [a.adj_low b d m]
    exact fun h => j (mem_erase.mp h).2
  have z := k.no_common t xu xy ne.symm g
  rw [a.adj_low b d m] at z
  rw [show adj (Link y L) x = adj (Link x L) y from congrArg pts (swap_link L x y)]
  refine ⟨?_,k.exact_degree t xy⟩
  intro i w
  have iy := (mem_erase.mp (link_pts (Link x L) y w)).1
  obtain ⟨ix,p⟩ := mem_erase.mp (link_pts L x (in_pts w))
  have iu : i ≠ u := fun h => g (rev_adj (h ▸ w))
  exact mem_erase.mpr ⟨iy,mem_sdiff.mpr ⟨mem_erase.mpr ⟨iu,
    by rwa [shadow_order a.costly.sz]⟩,fun h => disjoint_left.mp z (mem_erase.mpr ⟨ix,h⟩) w⟩⟩

end Profile


end Sauer.Links
