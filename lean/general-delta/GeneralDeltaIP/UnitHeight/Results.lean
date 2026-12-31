import GeneralDeltaIP.UnitHeight.Threshold
import GeneralDeltaIP.WiredSheet.Read

/-! # Unit heights are bounded by the packing limit

A vertex above the packing bound survives every threshold up to
that bound. Grounding forces a nonzero reading at each threshold,
giving one too many disjoint positive words.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

namespace UnitHeight

variable {V : Type} {N h A : ℕ} {D : Wiring V N} {B : Finset (Fin N)}
    {T : Matrix (Fin h) (Fin N) ℤ} {z : V → ℤ}

theorem positive (rep : D.Represents T B) (ground : D.Grounded A)
    (odd : ∀ w, z (D.rev w) = -z w) {v : V} {t : ℕ} (high : (t : ℤ) < |z v|)
    (box : ∀ i, word D z t i = 0 ∨ word D z t i = 1) :
    PositiveWord T univ (word D z t) := by
  let p (w) := (level t (z w) : ℝ)
  have sign : D.Odd p := fun w ↦ by simp [p, odd, level_neg]
  have read : D.read p = realGain (word D z t) := by
    funext i
    simp [p, Wiring.read, realGain, word]
  refine ⟨fun i hi ↦ (hi (mem_univ i)).elim, box, ?_, ?_⟩
  · have ker : realMatrix T *ᵥ realGain (word D z t) = 0 :=
      (rep.2.2 _).mpr ⟨0, p, fun _ _ ↦ rfl, mulVec_zero _, sign, by rw [zero_add, read]⟩
    have cast : realMatrix T *ᵥ realGain (word D z t) = realGain (T *ᵥ word D z t) :=
      funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec T _ j).symm
    rw [cast] at ker
    simpa [realGain, funext_iff] using ker
  intro eq
  obtain ⟨_, _, bound⟩ := groundAnchors D ground v
  have zero := bound p sign 0 le_rfl (fun i _ ↦ by simp [read, eq, realGain])
  have nz : p v ≠ 0 := by unfold p; exact_mod_cast level_ne high
  exact (abs_pos.mpr nz).not_ge (by simpa using zero)

end UnitHeight

theorem unitHeight : UnitHeight := by
  intro N h c A V _ D T B p rep ground levels limit v
  choose z eq using levels.2.1
  have odd (w) : z (D.rev w) = -z w := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_neg, ← eq, ← eq, levels.1]
  have step (i) : z (D.dst i) - z (D.src i) = 0 ∨ z (D.dst i) - z (D.src i) = 1 := by
    have hr : D.read p i = 0 ∨ D.read p i = 1 :=
      (em (i ∈ B)).elim (fun hi ↦ .inl (rep.1.zero p hi)) (fun hi ↦ .inr (levels.2.2 i hi))
    rw [Wiring.read, eq, eq] at hr
    exact_mod_cast hr
  by_contra! high
  rw [eq] at high
  have lt : (c : ℤ) < |z v| := by exact_mod_cast high
  obtain ⟨box, disj⟩ := UnitHeight.words (c := c+1) D z step
  exact (Nat.not_succ_le_self c) (limit (c+1) (fun t ↦ UnitHeight.word D z t.val)
    (fun t ↦ UnitHeight.positive rep ground odd (v := v) (by omega) (box t.val)) disj)

end GroupOptimization.GeneralDeltaIP.Gain
