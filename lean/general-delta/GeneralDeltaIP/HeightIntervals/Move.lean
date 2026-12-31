import GeneralDeltaIP.HeightIntervals.Interpolate

/-! # Integer endpoints of the interval of achievable readings -/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Matrix Gain Finset

variable {n : ℕ}

private theorem cast_dot (z y : Fin n → ℤ) :
    realGain z ⬝ᵥ realGain y = ((z ⬝ᵥ y : ℤ) : ℝ) := by
  simp [realGain,dotProduct]

theorem reading_interval (z l u : Fin n → ℤ) (ok : ∀ i, l i ≤ u i) :
    ∃ L U : ℤ, ∀ a : ℝ,
      Achieves z (realGain l) (realGain u) a ↔ (L : ℝ) ≤ a ∧ a ≤ (U : ℝ) := by
  let lo := fun i ↦ if 0 ≤ z i then l i else u i
  let hi := fun i ↦ if 0 ≤ z i then u i else l i
  have ord (i) : (l i : ℝ) ≤ u i := by exact_mod_cast ok i
  have ends (i) : ((l i : ℝ) ≤ lo i ∧ (lo i : ℝ) ≤ u i) ∧
      ((l i : ℝ) ≤ hi i ∧ (hi i : ℝ) ≤ u i) := by
    by_cases h : 0 ≤ z i <;> simp [lo,hi,h,ord]
  refine ⟨z ⬝ᵥ lo,z ⬝ᵥ hi,fun a ↦ ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,rfl⟩
    have term (i) : realGain z i * realGain lo i ≤ realGain z i * x i ∧
        realGain z i * x i ≤ realGain z i * realGain hi i := by
      by_cases h : 0 ≤ z i
      · have pos : 0 ≤ realGain z i := by simp [realGain,h]
        simpa [realGain,lo,hi,h] using And.intro (mul_le_mul_of_nonneg_left (hx i).1 pos)
          (mul_le_mul_of_nonneg_left (hx i).2 pos)
      have neg : realGain z i ≤ 0 := by simpa [realGain] using (le_of_not_ge h)
      simpa [realGain,lo,hi,h] using And.intro (mul_le_mul_of_nonpos_left (hx i).2 neg)
        (mul_le_mul_of_nonpos_left (hx i).1 neg)
    rw [← cast_dot,← cast_dot]
    exact ⟨sum_le_sum fun i _ ↦ (term i).1,sum_le_sum fun i _ ↦ (term i).2⟩
  rintro ⟨below,above⟩
  exact interpolate _ _ _ _ _ _ ⟨realGain lo,fun i ↦ (ends i).1,cast_dot _ _⟩
    ⟨realGain hi,fun i ↦ (ends i).2,cast_dot _ _⟩ below above

theorem move : Move := by
  intro n z l u a b attained preserve
  have ok (i) : l i ≤ u i := by
    obtain ⟨x,hx,_⟩ := attained
    simpa [realGain] using (hx i).1.trans (hx i).2
  obtain ⟨L,U,range⟩ := reading_interval z l u ok
  obtain ⟨low,high⟩ := (range a).mp attained
  exact (range b).mpr ⟨preserve.2 L low,preserve.1 U high⟩

end GroupOptimization.GeneralDeltaIP.Terrain
