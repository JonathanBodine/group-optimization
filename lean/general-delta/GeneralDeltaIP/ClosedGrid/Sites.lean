import GeneralDeltaChallenges.GainHull

/-! # The grid of supported binary words is finite and contains zero -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
  (F : Finset (Fin N)) (Q : ℕ)

/-- The witnesses are binary words even when Q is zero. -/
theorem sites_finite : (sites T W F Q).Finite := by
  let f (b : Fin N → Bool) := realGain (W *ᵥ (fun i ↦ if b i then 1 else 0))
  apply (Set.finite_range f).subset
  rintro _ ⟨p, ⟨x, _, hx, _, he⟩, rfl⟩
  refine ⟨fun i ↦ decide (x i = 1), ?_⟩
  have eq : (fun i ↦ if decide (x i = 1) then (1 : ℤ) else 0) = x := by
    funext i
    rcases hx i with hi | hi <;> simp [hi]
  unfold f
  rw [eq, he]

theorem zero_site : (0 : Fin r → ℝ) ∈ sites T W F Q := by
  refine ⟨0, ⟨0, fun _ _ ↦ rfl, fun _ ↦ Or.inl rfl, mulVec_zero _, ?_⟩, ?_⟩
  · rw [smul_zero, mulVec_zero]
  · ext
    simp [realGain]

end GroupOptimization.GeneralDeltaIP.Gain
