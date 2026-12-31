import GeneralDeltaChallenges.SheetModel
import GeneralDeltaIP.PatchSupport.Results
import GeneralDeltaIP.Saturation.Regular
import GeneralDeltaIP.ThinTransport.Results
import GeneralDeltaIP.LiftPad.Results
import GeneralDeltaIP.WordVertex.Results

/-! # Comparing the two contributions of a sheet model

Optimize the core using a TU presentation of its restricted equation
space. The remaining contribution is a weighted sum of literal heights
and admits a single patch test. The better of the two words suffices.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Cap Finset

variable {N h d l H : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {F : Finset (Fin N)}

private theorem dot_restrict (c : Fin N → ℝ) {x : Fin N → ℝ} (hx : On F x) :
    (c ∘ F.orderEmbOfFin rfl) ⬝ᵥ (x ∘ F.orderEmbOfFin rfl) = c ⬝ᵥ x := by
  calc
    _ = ∑ i : F, c i * x i :=
      (F.orderIsoOfFin rfl).toEquiv.sum_comp (fun i ↦ c i * x i)
    _ = ∑ i ∈ F, c i * x i := sum_attach F (fun i ↦ c i * x i)
    _ = _ := sum_subset (subset_univ F) fun i _ hi ↦ mul_eq_zero_of_right _ (hx i hi)

private theorem core_word (fit : Fits TUFamily (restrictCols F T))
    {u : Fin N → ℝ} (hu : Cone T F u) (box : ∀ i ∈ F, u i ≤ 1) (c : Fin N → ℝ) :
    ∃ y : Fin N → ℤ, On F y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      c ⬝ᵥ u ≤ c ⬝ᵥ realGain y := by
  obtain ⟨t, U, _, pres, tu, _⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (L := rowSpace (restrictCols F T)) (rho_le_iff.mp fit)
  let π := F.orderEmbOfFin rfl
  have ker := real_kernel_mono pres.2.le ((restrict_real T hu.1).trans hu.2.2)
  obtain ⟨z, bin, uz, obj, _⟩ := tu_word tu pres.1 (u ∘ π) (c ∘ π)
    (fun i ↦ ⟨hu.2.1 _, box _ (F.orderEmbOfFin_mem rfl i)⟩) ker
  obtain ⟨y, hy, by', eq⟩ := pad_word F z bin
  refine ⟨y, hy, by', ?_, ?_⟩
  · rw [← restrict_int T hy, eq]
    exact int_combined_kernel_mono (by simpa using pres.2.ge) uz uz
  have onY : On F (realGain y) := fun i hi ↦ by simp [realGain, hy i hi]
  rw [← dot_restrict c hu.1, ← dot_restrict c onY]
  rw [← eq] at obj
  exact obj

private theorem literal_word (D : SheetModel T F d l H)
    {p : D.V → ℝ} (rise : D.chart.Rising p (fraction d) H) (c : Fin N → ℝ) :
    letI := D.finite
    ∃ z : Fin N → ℤ, On F z ∧ (∀ i, z i = 0 ∨ z i = 1) ∧ T *ᵥ z = 0 ∧
      c ⬝ᵥ (∑ v, p v • realGain (D.term v)) ≤ ((l + 1 : ℝ) * H) * (c ⬝ᵥ realGain z) := by
  let _ := D.finite
  obtain ⟨i, X, test, score⟩ := patchSupport D.chart _ _ D.good p rise
    (fun v ↦ c ⬝ᵥ realGain (D.term v))
  obtain ⟨onF, bin, ker⟩ := D.word i X test
  refine ⟨∑ v ∈ X, D.term v, onF, bin, ker, ?_⟩
  have cast : realGain (∑ v ∈ X, D.term v) = ∑ v ∈ X, realGain (D.term v) := by
    funext j
    simp [realGain, Finset.sum_apply]
  rw [cast, dotProduct_sum, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  simpa only [mul_comm] using score

theorem modelSupport : ModelSupport := by
  intro N h d l H T F D x hx box ker c
  have nn (i) : 0 ≤ x i := by
    by_cases hi : i ∈ F
    · exact le_trans (by unfold fraction; positivity) (box i hi).1
    exact (hx i hi).ge
  obtain ⟨u, p, hu, le, eq, _, _, _, rise⟩ := D.read x ⟨hx, nn, ker⟩
  obtain ⟨y, hy, by', ty, obj⟩ := core_word D.regular hu
    (fun i hi ↦ (le i).trans (box i (D.subset hi)).2) c
  obtain ⟨z, hz, bz, tz, score⟩ := literal_word D (rise box) c
  rw [eq, dotProduct_add]
  push_cast
  rcases le_total (c ⬝ᵥ realGain y) (c ⬝ᵥ realGain z) with yz | zy
  · refine ⟨z, hz, bz, tz, ?_⟩
    linarith
  refine ⟨y, fun i hi ↦ hy i (mt (fun mem ↦ D.subset mem) hi), by', ty, ?_⟩
  linarith [mul_le_mul_of_nonneg_left zy (show 0 ≤ (l + 1 : ℝ) * H by positivity)]

end GroupOptimization.GeneralDeltaIP.Gain
