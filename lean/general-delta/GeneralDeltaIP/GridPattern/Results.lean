import GeneralDeltaIP.GridPattern.Connected
import GeneralDeltaIP.GridWindow.Results
import Mathlib.Combinatorics.Pigeonhole

/-! # Selecting strands with a common pattern

After dropping strands with a silent proper subset, a single pattern
occurs often enough. Restricting the window keeps the separating gaps.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Finset
open scoped Classical

private theorem common_pattern {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
    (color : I → T) (S : Set I) (l : ℕ) (many : Fintype.card T * l ≤ S.ncard) :
    ∃ Q ⊆ S, ∃ F, Q.ncard = l ∧ ∀ x ∈ Q, color x = F := by
  have enough : (univ : Finset T).card * l ≤ S.toFinset.card := by
    rw [card_univ,Set.toFinset_card,← Nat.card_eq_fintype_card (α := ↥S),Nat.card_coe_set_eq]
    exact many
  obtain ⟨F,_,le⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f := color)
    (fun i _ ↦ mem_univ (color i)) univ_nonempty enough
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq le
  exact ⟨Q,fun _ h ↦ Set.mem_toFinset.mp (mem_filter.mp (sub h)).1,F,
    by rw [Set.ncard_coe_finset,num],fun _ h ↦ (mem_filter.mp (sub h)).2⟩

theorem getRepeat : GetRepeat := by
  intro t l hl
  let d := Fintype.card (Set (Set (RowType t)))
  obtain ⟨k,pick⟩ := chooseWindow t (sumBudget t + d*l + 1) (by omega)
  refine ⟨k,?_⟩
  intro E _ U X Y P f order many
  obtain ⟨w,z,H,tab⟩ := readRows U X Y P t f order
  obtain ⟨T,W,Z,σ,size,win⟩ := pick U X Y P f z order many
  let bad := {C | ¬ MinimalSum w W C}
  have limit : (T ∩ bad).ncard ≤ sumBudget t :=
    badLimit U X Y P T t f w z H W Z σ tab win
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard T bad
  obtain ⟨Q,sub,F,num,same⟩ := common_pattern (pattern H Z) (T \ bad) l
    (show d*l ≤ (T \ bad).ncard by omega)
  have select := win.subset (sub.trans Set.sdiff_subset)
  have minimal (C : Set E) (c : C ∈ Q) : MinimalSum w W C := not_not.mp (sub c).2
  refine ⟨Q,w,z,H,W,Z,σ,F,num,tab,select,minimal,same,
    lastStrand U X Y P Q t f w z H W Z σ tab select minimal,?_⟩
  obtain ⟨C,c⟩ := (Set.ncard_pos Q.toFinite).mp (by omega)
  rw [← same C c,← win.types]
  exact patternConnection U X Y P t f w z H W C tab win.rows (select.sub c) (minimal C c)

end GroupOptimization.GeneralDeltaIP.Grid
