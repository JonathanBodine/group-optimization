import GeneralDeltaChallenges.GainHull
import GeneralDeltaIP.LiftPad.Results
import GeneralDeltaIP.ThinTransport.Results

/-! # Restricting the sites and the interior witness to a support

After deleting the zero coordinates, any presentation of the restricted
row space imposes the same kernel constraints. Padding binary words by
zero gives the converse inclusion for the sites.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r t d : ℕ}

private theorem int_transport {A : Matrix (Fin h) (Fin N) ℤ}
    {B : Matrix (Fin t) (Fin N) ℤ} (h : Cap.rowSpace A ≤ Cap.rowSpace B)
    {x : Fin N → ℤ} (hx : B *ᵥ x = 0) : A *ᵥ x = 0 :=
  int_combined_kernel_mono (h.trans le_sup_left) hx hx

theorem wordGain_restrict (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) (U : Matrix (Fin t) (Fin F.card) ℤ)
    (hU : Cap.rowSpace U = Cap.rowSpace (restrictCols F T)) (v : Fin r → ℤ) :
    WordGain T W F v ↔ WordGain U (restrictCols F W) univ v := by
  constructor
  · rintro ⟨x, hx, bx, ht, hw⟩
    exact ⟨x ∘ F.orderEmbOfFin rfl, fun i hi ↦ (hi (mem_univ i)).elim, fun i ↦ bx _,
      int_transport hU.le ((restrict_int T hx).trans ht), (restrict_int W hx).trans hw⟩
  rintro ⟨y, _, bys, ht, hw⟩
  obtain ⟨z, hz, bz, he⟩ := pad_word F y bys
  refine ⟨z, hz, bz, ?_, ?_⟩
  · rw [← restrict_int T hz, he]
    exact int_transport hU.ge ht
  · rw [← restrict_int W hz, he, hw]

theorem sites_restrict (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) (U : Matrix (Fin t) (Fin F.card) ℤ)
    (hU : Cap.rowSpace U = Cap.rowSpace (restrictCols F T)) (Q : ℕ) :
    sites T W F Q = sites U (restrictCols F W) univ Q := by
  simp only [sites, wordGain_restrict T W F U hU]

theorem InFace.restrict {T : Matrix (Fin h) (Fin N) ℤ} {F : Finset (Fin N)}
    {x : Fin N → ℝ} (hx : InFace T F d x) (U : Matrix (Fin t) (Fin F.card) ℤ)
    (hU : Cap.rowSpace U = Cap.rowSpace (restrictCols F T)) :
    InFace U univ d (x ∘ F.orderEmbOfFin rfl) :=
  ⟨fun i hi ↦ (hi (mem_univ i)).elim, fun i _ ↦ hx.2.1 _ (F.orderEmbOfFin_mem rfl i),
    real_kernel_mono hU.le ((restrict_real T hx.1).trans hx.2.2)⟩

end GroupOptimization.GeneralDeltaIP.Gain
