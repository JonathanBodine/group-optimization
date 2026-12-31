import GeneralDeltaIP.SafeThresholds.Selection
import GeneralDeltaIP.SafeThresholds.Middle
import GeneralDeltaIP.CutHeight.Order

/-! # Safe thresholds in every sufficiently long interval

Grid spacing greater than the height variation on each scope ensures
separation even after enlarging the lower threshold cut and shrinking
the higher one. A long sequence of ineffective cuts with a common
label thus supplies a safe middle threshold.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset CutSystem SafeThresholds

private theorem grid_separated {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V]
    {D : CutSystem I V G} {L : ℕ} {h : V → ℝ} (height : D.Height h L) (t : ℝ) :
    SafeThresholds.Separated D (fun j : ℕ ↦ above h (t + j * ((L : ℝ)+1))) := by
  intro j k lt Z W sub sup i hZ hW
  obtain ⟨_, _, y, hy, _, out⟩ := hZ
  obtain ⟨x, hx, _, _, inside, _⟩ := hW
  have lo : t + k * ((L : ℝ)+1) ≤ h x := mem_above.mp (sup inside)
  have hi : h y < t + j * ((L : ℝ)+1) := lt_of_not_ge fun e ↦ out (sub (mem_above.mpr e))
  have step : (j : ℝ)+1 ≤ k := by exact_mod_cast lt
  have gap := mul_le_mul_of_nonneg_right step (by positivity : 0 ≤ (L : ℝ)+1)
  linarith [(abs_le.mp (height.2 i x hx y hy)).2]

theorem safeThresholds : SafeThresholds := by
  intro q L
  have pos : 0 < SafeThresholds.count q := by unfold SafeThresholds.count; omega
  refine ⟨(SafeThresholds.count q : ℝ) * ((L : ℝ)+1), by positivity, ?_⟩
  intro G V I _ _ _ _ _ card D test h height t
  let r := fun j : ℕ ↦ t + j * ((L : ℝ)+1)
  let X := fun j ↦ above h (r j)
  have sep : SafeThresholds.Separated D X := grid_separated height t
  obtain ⟨f, a, l, bound, quiet, legal, label⟩ :=
    SafeThresholds.select card test X (fun j ↦ height.1 _) sep.apart
  refine ⟨r (f (mid q)), le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · exact add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (bound _).le) (by positivity)) _
  exact middle card test (X ∘ f) a l (fun _ ↦ height.1 _) legal quiet
    (fun j k lt ↦ sep _ _ (f.strictMono lt)) label

end GroupOptimization.GeneralDeltaIP.Packing
