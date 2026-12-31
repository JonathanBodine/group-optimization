import GeneralDeltaChallenges.TracePacking
import GeneralDeltaIP.TraceLimit.Results

/-!
# Rounding only once in the whole lifted system

A fractional point over the original unit box can be rounded in all
coordinates within distance strictly less than one. The projection is
a word on the same support and hence a sum of at most k circuits.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem traceBound : TraceBound := by
  intro N h n e k T E π F c tu full lim y hy onF box
  obtain ⟨z,hz,close⟩ := round_kernel c.tu c.full y hy
  have ker : realMatrix E *ᵥ realGain z = 0 := by
    rw [real_image,hz]
    ext
    simp [realGain]
  have proj := c.down _ ker
  change realMatrix T *ᵥ realGain (z ∘ π) = 0 at proj
  rw [real_image] at proj
  have kt : T *ᵥ (z ∘ π) = 0 := by simpa [realGain,funext_iff] using proj
  have bin (i) : z (π i) = 0 ∨ z (π i) = 1 := by
    have h := abs_lt.mp (close (π i))
    have lo : -1 < z (π i) := by exact_mod_cast (show -1 < (z (π i) : ℝ) by linarith [(box i).1])
    have hi : z (π i) < 2 := by exact_mod_cast (show (z (π i) : ℝ) < 2 by linarith [(box i).2])
    omega
  have support : On F (z ∘ π) := by
    intro i hi
    refine (bin i).resolve_right (fun e ↦ ?_)
    have h : y (π i) = 0 := onF i hi
    simpa [e,h] using close (π i)
  have bound := c.word_bound tu full lim support bin kt ker rfl
  intro j
  have h : |(z j : ℝ)| ≤ k := bound j
  linarith [abs_sub_abs_le_abs_sub (y j) (z j : ℝ),close j]

end GroupOptimization.GeneralDeltaIP.Gain
