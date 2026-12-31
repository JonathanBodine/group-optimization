import GeneralDeltaIP.WordVertex.Results

/-! # Integer decomposition of a dilated TU kernel box -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

/-- Round the average of the remaining words. Preserving both endpoints
ensures that subtracting the word lowers the upper bound by one. -/
private theorem peel (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (x : Fin N → ℤ) (hx : T *ᵥ x = 0) (box : ∀ i, 0 ≤ x i ∧ x i ≤ (↑(B + 1 : ℕ) : ℤ)) :
    ∃ u : Fin N → ℤ, (∀ i, u i = 0 ∨ u i = 1) ∧ T *ᵥ u = 0 ∧
      ∀ i, 0 ≤ (x - u) i ∧ (x - u) i ≤ (B : ℤ) := by
  let b : ℝ := (B + 1 : ℕ)
  have hb : 0 < b := by unfold b; positivity
  let z := b⁻¹ • realGain x
  have bz (i) : 0 ≤ z i ∧ z i ≤ 1 := by
    change 0 ≤ b⁻¹ * (x i : ℝ) ∧ b⁻¹ * (x i : ℝ) ≤ 1
    rw [← div_eq_inv_mul, div_le_iff₀ hb, one_mul]
    unfold b
    exact ⟨div_nonneg (by exact_mod_cast (box i).1) hb.le, by exact_mod_cast (box i).2⟩
  have hz : realMatrix T *ᵥ z = 0 := by
    have cast : realMatrix T *ᵥ realGain x = realGain (T *ᵥ x) :=
      funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec T x i).symm
    unfold z
    rw [mulVec_smul, cast, hx]
    ext
    simp [realGain]
  obtain ⟨u, hu, ht, _, he⟩ := tu_word tu full z 0 bz hz
  refine ⟨u, hu, ht, fun i ↦ ?_⟩
  have lo (h0 : x i = 0) : u i = 0 := (he i).1 (by simp [z, realGain, h0])
  have hi (h1 : x i = (↑(B + 1 : ℕ) : ℤ)) : u i = 1 := by
    apply (he i).2
    change b⁻¹ * (x i : ℝ) = 1
    rw [h1, Int.cast_natCast]
    exact inv_mul_cancel₀ hb.ne'
  rw [Pi.sub_apply]
  have := box i
  have := hu i
  omega

/-- Write a kernel vector with entries in [0,B] as a sum of B binary
kernel vectors, allowing repetitions and zero words. -/
theorem decompose_words (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) (x : Fin N → ℤ) (hx : T *ᵥ x = 0)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ (B : ℤ)) :
    ∃ y : Fin B → Fin N → ℤ, (∀ j i, y j i = 0 ∨ y j i = 1) ∧
      (∀ j, T *ᵥ y j = 0) ∧ ∑ j, y j = x := by
  induction B generalizing x with
  | zero =>
    have e : x = 0 := funext fun i ↦ le_antisymm (by simpa using (box i).2) (box i).1
    exact ⟨0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, by simp [e]⟩
  | succ B ih =>
    obtain ⟨u, hu, ht, hb⟩ := peel tu full x hx box
    obtain ⟨y, hy, hty, he⟩ := ih (x - u) (by rw [mulVec_sub, hx, ht, sub_zero]) hb
    refine ⟨Fin.cons u y, ?_, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hu
      | succ j => simpa using hy j
    · intro j
      cases j using Fin.cases with
      | zero => exact ht
      | succ j => simpa using hty j
    · simp [Fin.sum_univ_succ, he]

end GroupOptimization.GeneralDeltaIP.Gain
