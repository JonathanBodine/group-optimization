import GeneralDeltaIP.PotentialRegular.Pulses

/-! # Kernel and spanning properties of oriented pulses

Every pulse is a reading of an odd signed indicator. Conversely a
row annihilating the chosen pulses annihilates all of them, since
the opposite literal has the negative pulse. The pulse expansion
then gives orthogonality to every odd reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.PotentialRegular

open Matrix Finset
open scoped Classical

variable {V : Type} {N h : ℕ} {D : Wiring V N} {X : Finset V}
    {T : Matrix (Fin h) (Fin N) ℤ} {B : Finset (Fin N)}

theorem pulses_inside (rep : D.Represents T B) (v : V) :
    realMatrix T *ᵥ realGain ((pulses D X).row v) = 0 := by
  by_cases hv : v ∈ X
  · let p : V → ℝ := fun w ↦ (if w = v then 1 else 0) - (if D.rev w = v then 1 else 0)
    have odd : D.Odd p := fun w ↦ by simp [p]
    refine (rep.2.2 _).mpr ⟨0, p, fun _ _ ↦ rfl, mulVec_zero _, odd, ?_⟩
    funext i
    simp [realGain, pulses, hv, Wiring.pulse, Wiring.read, p]
  have zero : realGain ((pulses D X).row v) = 0 := by
    funext i
    simp [pulses, hv, realGain]
  rw [zero, mulVec_zero]

private theorem reverse (D : Wiring V N) (v : V) :
    realGain (D.pulse (D.rev v)) = -realGain (D.pulse v) := by
  have swap (w) : w = D.rev v ↔ D.rev w = v := by
    constructor
    · rintro rfl
      exact D.inv _
    · intro e
      rw [← e, D.rev_rev]
  funext i
  simp only [realGain, Wiring.pulse, swap, D.rev_rev, Pi.neg_apply, Int.cast_sub]
  abel

theorem pulses_orthogonal [Fintype V] (cover : ∀ v, v ∈ X ∨ D.rev v ∈ X)
    {y : Fin N → ℝ} (zero : ∀ v, realGain ((pulses D X).row v) ⬝ᵥ y = 0)
    {p : V → ℝ} (odd : D.Odd p) : D.read p ⬝ᵥ y = 0 := by
  have selected (v) (hv : v ∈ X) : realGain (D.pulse v) ⬝ᵥ y = 0 := by
    have eq : (pulses D X).row v = D.pulse v := by funext i; simp [pulses, hv]
    rw [← eq]
    exact zero v
  have all (v) : realGain (D.pulse v) ⬝ᵥ y = 0 := by
    rcases cover v with hv | hv
    · exact selected v hv
    simpa only [reverse, neg_dotProduct, neg_eq_zero] using selected _ hv
  rw [pulseExpansion D p odd, sum_dotProduct]
  exact sum_eq_zero fun v _ ↦ by rw [smul_dotProduct, all, smul_zero]

end GroupOptimization.GeneralDeltaIP.Gain.PotentialRegular
