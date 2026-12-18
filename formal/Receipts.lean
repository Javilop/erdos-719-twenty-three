import DoubleDuty

/- Summing the savings at the arriving point and along directed conflicts. -/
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

omit [Inhabited α] in
theorem tally (F M : Family α) :
    (Singles F M).card + quietRows F M + books F M + others F M = M.card := by
  classical
  have one : ∀ U ∈ M, (if (alts F M U).card = 1 then 1 else 0) +
      emptyRow F M U + book F M U + several F M U = 1 := by
    intro U _
    by_cases z : (alts F M U).card = 0
    · simp [several,emptyRow,book,z]
    by_cases e : (alts F M U).card = 1
    · simp [several,emptyRow,book,e]
    have two : 2 ≤ (alts F M U).card := by omega
    by_cases q : book F M U = 0
    · simp [several,emptyRow,two,e,z,q]
    have w : book F M U = 1 := by unfold book at q ⊢; split_ifs at q ⊢ <;> omega
    simp [several,emptyRow,two,e,z,w]
  have q := sum_congr (s₁:=M) rfl one
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ←card_filter,sum_const,smul_eq_mul,mul_one] at q
  exact q

def gross (F M : Family α) (U : Finset α) :=
  if U ∈ Singles F M then 1 else ∑ v ∈ pts F, tau 2 (block v F M U)

omit [Inhabited α] in
theorem net_sharp (m : MaximalSize F M) (sz : Uniform 4 F)
    (n : 12 ≤ (pts F).card) (u : U ∈ M) :
    gross F M U + emptyRow F M U + ((pts F).card-10)*book F M U ≤
      1+((pts F).card-7)*book F M U + several F M U + 2*fat F M U +
        ((pts F).card-10)*long F M U := by
  unfold gross
  by_cases one : U ∈ Singles F M
  · have eq := (in_singles.mp one).2
    rw [if_pos one]
    simp [emptyRow,book,eq]
    omega
  rw [if_neg one]
  have z := row_net m sz u n
  by_cases full : long F M U = book F M U
  · rw [full]; omega
  have e : book F M U = 1 ∧ long F M U = 0 ∧
      3 ≤ (alts F M U).card ∧ (alts F M U).card ≤ 4 := by
    unfold book long at full ⊢
    split_ifs at full ⊢ <;> omega
  have cr : (∑ v ∈ pts F, tau 2 (block v F M U)) ≤ (alts F M U).card :=
    le_trans (sum_le_sum fun _ _ => tau_card (block_size sz)) (block_count F M U)
  rw [e.1,e.2.1,mul_one,mul_one,mul_zero]
  unfold emptyRow
  split <;> omega

omit [Inhabited α] in
theorem collected (m : MaximalSize F M) (sz : Uniform 4 F) :
    (∑ v ∈ pts F, tau 2 (arrive v F M)) ≤ pay F M M := by
  apply sum_le_sum
  intro v _
  apply tau_mono _ (portion_size sz)
  intro T t
  obtain ⟨U,u,p,vu⟩ := arrival_private m sz t
  exact mem_biUnion.mpr ⟨U,u,in_block.mpr ⟨vu,(at_link.mp (arrives.mp t).1).1,p⟩⟩

omit [Inhabited α] in
theorem add_singles (m : MaximalSize F M) (sz : Uniform 4 F) {ρ : ℕ}
    (save : pay F M (Singles F M) + ρ ≤ (Singles F M).card) :
    (∑ v ∈ pts F, tau 2 (arrive v F M)) + ρ ≤ ∑ U ∈ M, gross F M U := by
  let L := Singles F M
  have l : L ⊆ M := filter_subset _ M
  have a : ∑ U ∈ L, gross F M U = L.card := by
    have d := sum_congr (s₁:=L) rfl
      (show ∀ U ∈ L, gross F M U = 1 from fun _ u => if_pos u)
    simpa using d
  have b : pay F M (M \ L) ≤ ∑ U ∈ M \ L, gross F M U := by
    apply (pay_trivial sz M (M \ L)).trans
    apply sum_le_sum
    intro U u
    exact le_of_eq (if_neg (show U ∉ Singles F M from (mem_sdiff.mp u).2)).symm
  have q : pay F M M ≤ pay F M (M \ L) + pay F M L := pay_sub sz
    (by intro i u; by_cases z : i ∈ L
        · exact mem_union_right _ z
        exact mem_union_left _ (mem_sdiff.mpr ⟨u,z⟩))
  have c := collected m sz
  rw [←sum_sdiff l,a]
  change pay F M L + ρ ≤ L.card at save
  omega

omit [Inhabited α] in
theorem refined_bill (m : MaximalSize F M) (sz : Uniform 4 F)
    (n : 12 ≤ (pts F).card) {ρ : ℕ}
    (save : pay F M (Singles F M) + ρ ≤ (Singles F M).card) :
    (∑ v ∈ pts F, bill v F M) + quietRows F M + ρ + ((pts F).card-10)*books F M ≤
    13*M.card + ((pts F).card-7)*books F M + others F M + ((pts F).card-10)*longs F M := by
  have c := sum_le_sum (s:=M) (fun U u => net_sharp m sz n (U:=U) u)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,←mul_sum] at c
  have r := discount_count m sz
  have q := sum_congr (s₁:=pts F) rfl (fun v _ => bill_count v F M)
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,←mul_sum,degree_sum m sz] at q
  have e := add_singles m sz save
  unfold books others quietRows longs
  omega

theorem savings (h : FirstFailure F) (low : UpToNine α) (m : MaximalSize F M) :
    ∃ (ρ t j : ℕ), t + 2*ρ = (Singles F M).card ∧
      (t ≤ j ∨ t + 2 ≤ 2*j) ∧ 3*longs F M + j < M.card ∧
      (∑ v ∈ pts F, bill v F M) + quietRows F M + ρ + ((pts F).card-10)*books F M ≤
        13*M.card + ((pts F).card-7)*books F M + others F M + ((pts F).card-10)*longs F M := by
  classical
  have ex : ∀ U ∈ Singles F M, ∃ P, Private M F U P := by
    intro U u
    obtain ⟨P,p⟩ := card_pos.mp (show 0 < (alts F M U).card by rw [(in_singles.mp u).2];decide)
    exact ⟨P,is_alt.mp p⟩
  choose! g priv using ex
  obtain ⟨ρ,A,sub,w,z,e⟩ := pair_up m h.sz (Subset.refl _) priv
  have dm : A ⊆ M := sub.trans (filter_subset _ M)
  obtain ⟨B,inc,l,j⟩ := direct_many (R:=Conflict F M g) (fun _ _ d => d.rev)
    (fun _ d => d.1 rfl) (fun _ u => degree_three m h.sz dm (fun _ i => priv _ (sub i)) u)
  have q := credit m h.sz (inc.trans sub) (fun _ r => priv _ (sub (inc r)))
    (fun i a k b => e i (inc a) k (inc b)) l
  have f := h.fail
  rw [max_nup m] at f
  exact ⟨ρ,A.card,B.card,w,j,by omega, refined_bill m h.sz (h.order low) z⟩

end Exchange


end Sauer.Links
