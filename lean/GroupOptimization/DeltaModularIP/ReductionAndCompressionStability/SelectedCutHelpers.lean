import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions
import GroupOptimization.DeltaModularIP.Shared.Wing.Merge

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

theorem selectedCut_aux_shows [Fintype E] [Fintype C] {V : BinarySpace E}
    {p : E → C} {J : Set E} {M : Finset C} (sel : Selection V p J M) (c : C) :
    Shared.Wing.Shows (cleared V J) (block p c) Set.univ := by
  by_cases h : conn V (block p c) = 2
  · exact sel.directions c h
  have hp : Block.Pivots V p J := sel.bases
  have bound := hp.fiber_rank c
  rw [← conn_eq] at bound
  have low : finrank (ZMod 2) (Binary.project (cleared V J) (block p c)) ≤ 1 :=
    bound.trans_le (by change conn V (block p c) ≤ 1; have := sel.order c; omega)
  rintro g hg ⟨x, hx, ne⟩
  obtain ⟨S, card, eq⟩ := hg.sparse
  have pos : 0 < S.card := Finset.card_pos.mpr (by
    by_contra! empty
    exact ne (by simp [eq x hx, empty]))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  exact ⟨i, Set.mem_univ _, fun y hy ↦ by simpa using (eq y hy).symm⟩

end GroupOptimization.DeltaModularIP.Reduction
end
