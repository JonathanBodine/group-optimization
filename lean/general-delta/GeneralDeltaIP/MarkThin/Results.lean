import GeneralDeltaIP.MarkThin.Round

/-! # Removing the additive loss in marked cut inequalities

If every proposed subfamily fails, take a rounded witness on the side
with fewer global marks. Each witness increases the excess of twice
the mark count over the order by at least one, while adding at most
the requested number of marks plus the original loss.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Binary
open scoped Classical

namespace Thinning

variable {ι C : Type} {e : C → Fin 3 → ι} {M L : Finset C} {S T : Set ι}
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {l u : ℕ}

theorem clean_compl (h : Clean e M S) : Clean e M Sᶜ := by
  intro c hc i
  rw [Set.mem_compl_iff,h c hc,votes_compl]

theorem clean_union (hs : Clean e M S) (ht : Clean e M T) :
    Clean e M (S ∪ T) ∧ side e M (S ∪ T) = side e M S ∪ side e M T := by
  have both (c) (hc : c ∈ M) (i) :
      e c i ∈ S ∪ T ↔ votes (e c) S ∨ votes (e c) T := by
    rw [Set.mem_union,hs c hc,ht c hc]
  have eq (c) (hc : c ∈ M) := votes_iff (both c hc)
  refine ⟨fun c hc i ↦ (both c hc i).trans (eq c hc).symm,?_⟩
  ext c
  by_cases hc : c ∈ M
  · simp [side,hc,eq c hc]
  simp [side,hc]

theorem partition (e : C → Fin 3 → ι) (M : Finset C) (S : Set ι) :
    (side e M Sᶜ).card + (side e M S).card = M.card := by
  have eq : side e M Sᶜ = M \ side e M S := by
    ext c
    simp only [side,mem_filter,mem_sdiff,votes_compl]
    tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

theorem restrict (sub : L ⊆ M) (eq : side e M S = side e M T) :
    side e L S = side e L T := by
  apply side_eq
  intro c hc
  have h : c ∈ side e M S ↔ c ∈ side e M T := by rw [eq]
  simpa [side,sub hc] using h

variable [Fintype ι]

/-- Round the witness without changing the votes on the proposed
subfamily. Choose the smaller side with respect to all marks. -/
theorem witness (sep : Separated e M) (sum : ∀ c ∈ M, SumLaw B (e c))
    (links : Links B e M u) (sub : L ⊆ M) (fail : ¬ Links B e L 0) :
    ∃ T, Clean e M T ∧ cutOrder B T < 2 * (side e L T).card ∧
      (side e M T).card ≤ L.card + u := by
  unfold Links at fail
  obtain ⟨S,hS⟩ := not_forall.mp fail
  obtain ⟨T,ht,eq,le⟩ := Mark.round B e M S sep sum
  have bad : cutOrder B T < 2 * min (side e L T).card (side e L Tᶜ).card := by
    have hl := restrict sub eq
    have hr := partition e L T
    have hs := partition e L S
    rw [hl] at hr ⊢
    rw [show (side e L Tᶜ).card = (side e L Sᶜ).card by omega]
    exact le.trans_lt (by simpa using hS)
  have small (D : Set ι) (order : cutOrder B D < 2 * (side e L D).card)
      (few : (side e M D).card ≤ (side e M Dᶜ).card) :
      (side e M D).card ≤ L.card + u := by
    have link := links D
    rw [min_eq_left few] at link
    have count : (side e L D).card ≤ L.card := card_le_card (filter_subset _ _)
    omega
  rcases le_total (side e M T).card (side e M Tᶜ).card with h | h
  · have lo := bad.trans_le (Nat.mul_le_mul_left 2 (min_le_left ..))
    exact ⟨T,ht,lo,small T lo h⟩
  have lo : cutOrder B Tᶜ < 2 * (side e L Tᶜ).card := by
    rw [cutOrder_compl]
    exact bad.trans_le (Nat.mul_le_mul_left 2 (min_le_right ..))
  exact ⟨Tᶜ,clean_compl ht,lo,small Tᶜ lo (by rw [compl_compl]; exact h)⟩

theorem grow (sep : Separated e M) (sum : ∀ c ∈ M, SumLaw B (e c))
    (links : Links B e M u) (fail : ∀ L ⊆ M, L.card = l → ¬ Links B e L 0)
    (large : 2 * ((u+1) * (l+u)) + l ≤ M.card)
    (i : ℕ) (hi : i ≤ u+1) :
    ∃ S, Clean e M S ∧ cutOrder B S + i ≤ 2 * (side e M S).card ∧
      (side e M S).card ≤ i * (l+u) := by
  induction i with
  | zero =>
    refine ⟨∅,?_,?_,?_⟩ <;> simp [Clean,side,votes]
  | succ i ih =>
    obtain ⟨S,hs,lo,size⟩ := ih (by omega)
    have enough : l ≤ (side e M Sᶜ).card := by
      have := size.trans (Nat.mul_le_mul_right _ (show i ≤ u+1 by omega))
      have := partition e M S
      omega
    obtain ⟨L,hl,card⟩ := exists_subset_card_eq enough
    have sub : L ⊆ M := hl.trans (filter_subset _ _)
    obtain ⟨T,ht,lt,bound⟩ := witness sep sum links sub (fail L sub card)
    obtain ⟨clean,eq⟩ := clean_union hs ht
    have dis : Disjoint (side e M S) (side e L T) := by
      refine disjoint_left.mpr fun c h h' ↦ ?_
      exact (votes_compl _ _).mp (mem_filter.mp (hl (mem_filter.mp h').1)).2
        (mem_filter.mp h).2
    have more : side e M S ∪ side e L T ⊆ side e M (S ∪ T) := by
      rw [eq]
      exact union_subset_union (Subset.refl _) (filter_subset_filter _ sub)
    have lower := card_le_card more
    rw [card_union_of_disjoint dis] at lower
    refine ⟨S ∪ T,clean,?_,?_⟩
    · have := cutOrder_union_le B S T
      omega
    rw [eq,Nat.succ_mul]
    exact (card_union_le ..).trans (Nat.add_le_add size (by rwa [card] at bound))

end Thinning

theorem thin : Thin := by
  intro u l
  refine ⟨2 * ((u+1) * (l+u)) + l,?_⟩
  intro ι C _ B e M large sep sum links
  by_contra! fail
  obtain ⟨S,_,lo,size⟩ := Thinning.grow sep sum links fail large (u+1) le_rfl
  have := Thinning.partition e M S
  have link := links S
  rw [min_eq_left (by omega)] at link
  omega

end GroupOptimization.GeneralDeltaIP.Mark
