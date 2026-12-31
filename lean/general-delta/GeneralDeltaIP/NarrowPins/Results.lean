import GeneralDeltaChallenges.ConeWidth
import GeneralDeltaIP.ClosedGrid.Sites
import GeneralDeltaIP.FullWidth.Directional
import GeneralDeltaIP.PositiveResidual.Results
import GeneralDeltaIP.Saturation.Regular
import GeneralDeltaIP.ThinTransport.Results

/-!
# Pinning a narrow integral form on the nonnegative cone

Pass to a TU presentation for optimization and residual pinning.
A word for that presentation is also a word for the original equations.
Testing both signs against the zero site bounds both residual supports.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Cap

namespace NarrowPins

variable {N h r t K : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {U : Matrix (Fin t) (Fin N) ℤ} {a : Fin r → ℤ}

private theorem subset (sub : rowSpace T ≤ rowSpace U) :
    sites U W univ 1 ⊆ sites T W univ 1 := by
  rintro v ⟨p, ⟨y, onF, bin, ker, gain⟩, eq⟩
  have ty := int_combined_kernel_mono
    (sub.trans (show rowSpace U ≤ rowSpace U ⊔ rowSpace U from le_sup_left)) ker ker
  exact ⟨p, ⟨y, onF, bin, ty, gain⟩, eq⟩

theorem one_side (fit : Fits TUFamily T)
    (bound : ∀ v ∈ sites T W univ 1, realGain a ⬝ᵥ v ≤ (K : ℝ)) :
    ∃ S : Finset (Fin N), S.card ≤ K ∧
      ∀ x, Cone T (univ \ S) x → realGain a ⬝ᵥ (realMatrix W *ᵥ x) ≤ 0 := by
  obtain ⟨t, U, _, hu, tu, _⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (L := rowSpace T) (rho_le_iff.mp fit)
  have cast : realGain (a ᵥ* W) = realGain a ᵥ* realMatrix W :=
    funext fun i ↦ (Int.castRingHom ℝ).map_vecMul W a i
  have small (x : Fin N → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
      (ker : realMatrix U *ᵥ x = 0) : realGain (a ᵥ* W) ⬝ᵥ x ≤ (K : ℝ) := by
    obtain ⟨v, hv, le⟩ := word_above tu hu.1 W (realGain a) x box ker
    rw [cast, ← dotProduct_mulVec]
    exact le.trans (bound v (subset hu.2.ge hv))
  obtain ⟨S, size, pin⟩ := positiveResidual U tu (a ᵥ* W) K small
  refine ⟨S, size, ?_⟩
  intro x hx
  rw [dotProduct_mulVec, ← cast]
  exact pin x hx.2.1 (real_kernel_mono hu.2.le hx.2.2)
    (fun i hi ↦ hx.1 i fun mem ↦ (mem_sdiff.mp mem).2 hi)

private theorem more {S R : Finset (Fin N)} (sub : S ⊆ R) {x : Fin N → ℝ}
    (hx : Cone T (univ \ R) x) : Cone T (univ \ S) x :=
  ⟨fun i miss ↦ hx.1 i fun mem ↦ miss (sdiff_subset_sdiff Subset.rfl sub mem), hx.2⟩

theorem both (fit : Fits TUFamily T)
    (width : ∀ v ∈ sites T W univ 1, ∀ w ∈ sites T W univ 1,
      realGain a ⬝ᵥ (v - w) < (K : ℝ)) :
    ∃ S : Finset (Fin N), S.card ≤ 2*K ∧
      ∀ x, Cone T (univ \ S) x → realGain a ⬝ᵥ (realMatrix W *ᵥ x) = 0 := by
  have zero := zero_site T W univ 1
  have neg : realGain (-a) = -realGain a := by ext; simp [realGain]
  obtain ⟨S, hs, pos⟩ := one_side (K := K) (a := a) (W := W) fit
    (fun v hv ↦ by simpa using (width v hv 0 zero).le)
  obtain ⟨R, hr, nonpos⟩ := one_side (K := K) (a := -a) (W := W) fit
    (fun v hv ↦ by simpa [neg, neg_dotProduct, dotProduct_neg] using (width 0 zero v hv).le)
  refine ⟨S ∪ R, (card_union_le S R).trans (by omega), ?_⟩
  intro x hx
  have lo := nonpos x (more subset_union_right hx)
  rw [neg, neg_dotProduct, neg_nonpos] at lo
  exact le_antisymm (pos x (more subset_union_left hx)) lo

end NarrowPins

theorem narrowPins : NarrowPins := by
  intro N h r K T W fit narrow
  unfold Wide at narrow
  push Not at narrow
  obtain ⟨a, nz, width⟩ := narrow
  obtain ⟨S, size, vanish⟩ := NarrowPins.both fit width
  exact ⟨a, S, nz, size, vanish⟩

end GroupOptimization.GeneralDeltaIP.Gain
