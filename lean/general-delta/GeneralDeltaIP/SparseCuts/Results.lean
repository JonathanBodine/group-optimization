import GeneralDeltaChallenges.SafeThresholds
import GeneralDeltaIP.MarkedTypes.Results

/-! # Only a bounded number of pairwise separated cuts can be effective -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

theorem sparseCuts : SparseCuts := by
  intro G V I _ _ _ _ _ q card D test R _ X ok eff apart
  choose a ha nz using eff
  have estimate := markedTypes (fun r ↦ ∑ i, (a r i).1) (fun r ↦ ∑ i, (a r i).2)
    (fun r ↦ {r}) 1 (fun _ ↦ 1) 1 nz (by simp) (by simp) (by simp)
    (by intro r; simp) (by
      intro m hm f disj zero
      apply test m (hm.trans card) (X ∘ f) (a ∘ f) (fun i ↦ ok _) (fun i ↦ ha _) _ zero
      intro i j ne
      exact apart (by simpa using disj ne))
  have le : (Fintype.card R : ℝ) ≤ 2 * Fintype.card G := by simpa using estimate
  exact (show Fintype.card R ≤ 2 * Fintype.card G by exact_mod_cast le).trans
    (Nat.mul_le_mul_left _ card)

end GroupOptimization.GeneralDeltaIP.Packing
