import GeneralDeltaChallenges.PositivePacking

/-! # Extending a partial packing to a full partition -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ} {J : Type} [Fintype J]

private theorem complete_bound (hf : Maximum T z f) (g : J → Fin N → ℤ)
    (hg : ∀ j, PositiveWord T univ (g j)) (he : ∑ j, g j = z) : Fintype.card J ≤ m := by
  let e := (Fintype.equivFin J).symm
  refine hf.maximal (g ∘ e) ⟨fun i ↦ (hg (e i)).2.1, fun i ↦ (hg (e i)).2.2.1,
    fun i ↦ (hg (e i)).2.2.2, ?_⟩
  exact (Equiv.sum_comp e g).trans he

/-- A packing bounded coordinatewise by the original word is no larger
than a maximum partition. Any unused positions form one more part. -/
theorem Maximum.partial_bound (hf : Maximum T z f) (hz : ∀ i, z i = 0 ∨ z i = 1)
    (g : J → Fin N → ℤ) (hg : ∀ j, PositiveWord T univ (g j))
    (hle : ∑ j, g j ≤ z) : Fintype.card J ≤ m := by
  let u := z - ∑ j, g j
  by_cases hu : u = 0
  · exact complete_bound hf g hg (sub_eq_zero.mp hu).symm
  have bu (i) : u i = 0 ∨ u i = 1 := by
    have lo : 0 ≤ (∑ j, g j) i := by
      rw [Finset.sum_apply]
      exact sum_nonneg fun j _ ↦ by have := (hg j).2.1 i; omega
    have hi : (∑ j, g j) i ≤ z i := hle i
    have := hz i
    unfold u
    rw [Pi.sub_apply]
    omega
  have tu : T *ᵥ u = 0 := by
    unfold u
    rw [mulVec_sub, ← hf.total, mulVec_sum, mulVec_sum,
      sum_eq_zero (fun i _ ↦ hf.ker i), sum_eq_zero (fun j _ ↦ (hg j).2.2.1), sub_zero]
  let w : J ⊕ Unit → Fin N → ℤ := Sum.elim g (fun _ ↦ u)
  have hw : ∀ j, PositiveWord T univ (w j) := by
    rintro (j | j)
    · exact hg j
    exact ⟨fun i hi ↦ (hi (mem_univ i)).elim, bu, tu, hu⟩
  have ew : ∑ j, w j = z := by simp [Fintype.sum_sum_type, w, u]
  exact le_trans (by simp) (complete_bound hf w hw ew)

end GroupOptimization.GeneralDeltaIP.Gain
