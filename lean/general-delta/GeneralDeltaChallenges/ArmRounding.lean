import GeneralDeltaChallenges.Coupled

/-! # Interpolation of integral lifts on an arm

The original coordinates in F are binary and the pins J are fixed at
zero. Other coordinates may have arbitrary integer values. The readout
can repeat positions and may overlap either of the two sets.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

/-- An integral kernel lift with prescribed binary coordinates and pins. -/
structure ArmLift {n h : ℕ} (T : Matrix (Fin h) (Fin n) ℤ) (F J : Finset (Fin n))
    (u : Fin n → ℤ) : Prop where
  ker : T *ᵥ u = 0
  bits : ∀ i ∈ F, u i = 0 ∨ u i = 1
  pins : ∀ i ∈ J, u i = 0

/-- The point a fraction t of the way from u to v. -/
def armMix {n : ℕ} (u v : Fin n → ℤ) (t : ℝ) : Fin n → ℝ :=
  (1 - t) • realGain u + t • realGain v

/-- Round two complementary mixtures while preserving their sum.
Integral readings of the mixtures are attained exactly. -/
def ArmRounding : Prop :=
  ∀ {n h : ℕ} {ι : Type} (T : Matrix (Fin h) (Fin n) ℤ) (F J : Finset (Fin n))
    (π : ι → Fin n), T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    ∀ u v, ArmLift T F J u → ArmLift T F J v →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ q : ι → ℤ, (∀ i, armMix u v t (π i) = (q i : ℝ)) →
    ∃ w w', ArmLift T F J w ∧ ArmLift T F J w' ∧ w + w' = u + v ∧
      w ∘ π = q ∧ w' ∘ π = u ∘ π + v ∘ π - q ∧
      (∀ i, |armMix u v t i - (w i : ℝ)| < 1) ∧ ∀ i, |armMix v u t i - (w' i : ℝ)| < 1

end GroupOptimization.GeneralDeltaIP.Gain
