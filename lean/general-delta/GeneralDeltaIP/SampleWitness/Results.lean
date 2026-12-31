import GeneralDeltaChallenges.SampleWitness
import GeneralDeltaIP.BlockStair.Results

/-! # Distinguishing rows by reversing a triangular sample -/

namespace GroupOptimization.GeneralDeltaIP.Sample

open Function

theorem distinguish : Distinguish := by
  classical
  intro I J _ _ A n large
  rw [Set.ncard_eq_toFinset_card'] at large
  have size : 2^n < 2 * (Set.range A).toFinset.card := by
    have : 0 < 2^n := by positivity
    omega
  obtain ⟨g,d,r,_,mem,diag,off⟩ := Block.Stair.triangular n _ size
  choose f hf using fun i ↦ (show ∃ a, A a = d i from Set.mem_toFinset.mp (mem i))
  have ne (i) : d i (g i) ≠ r (g i) := by
    intro eq
    have h := diag i
    rw [eq, sub_self] at h
    exact zero_ne_one h
  have diff (i j) (lt : i < j) : d i ≠ d j := by
    intro eq
    exact ne j (by rw [← eq]; exact off i j lt)
  have row : Injective (A ∘ f) := by
    intro i j eq
    simp only [comp_apply, hf] at eq
    exact le_antisymm (le_of_not_gt fun lt ↦ diff j i lt eq.symm)
      (le_of_not_gt fun lt ↦ diff i j lt eq)
  have col : Injective g := by
    intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (ne i (by rw [eq]; exact off i j lt)).elim
    · exact same
    exact (ne j (by rw [← eq]; exact off j i gt)).elim
  refine ⟨f ∘ Fin.rev, g ∘ Fin.rev, row.comp Fin.rev_injective, col.comp Fin.rev_injective, ?_⟩
  intro i j lt
  simp only [comp_apply, hf, off _ _ (Fin.rev_lt_rev.mpr lt)]
  exact ne i.rev

end GroupOptimization.GeneralDeltaIP.Sample
