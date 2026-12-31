import GeneralDeltaIP.ArmComposition.Results

/-!
# Forced values on a quiet arm

Opposite lifts have opposite values, as their sum is positive with
zero trace. Nonnegative multiples of either lift then provide a
cancelling trace for every signed coefficient.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.HighMotion

open Finset Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {u v : Fin A.n → ℤ}
variable {t s : Transfer}

private theorem scale (hu : A.Positive u) (i : ℤ) (hi : 0 ≤ i) :
    A.Positive (i • u) := by
  refine ⟨by rw [mulVec_smul, hu.ker, smul_zero], ?_, ?_⟩
  · intro a ha
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hi (hu.pos a ha)
  · intro a ha
    rw [Pi.smul_apply, hu.pins _ ha, smul_zero]

theorem axis_value (quiet : A.Quiet) (pos : A.Can t) (neg : A.Can (-t)) :
    ∃ v : ℤ, (t = 0 → v = 0) ∧ ∀ i : ℤ,
      ∃ x, A.Positive x ∧ x ∘ A.σ = i • t ∧ A.value x = i * v := by
  obtain ⟨x, hx, tx⟩ := pos
  obtain ⟨y, hy, ty⟩ := neg
  have cancel : A.value x + A.value y = 0 := by
    rw [← map_add]
    apply quiet _ (hx.positive.add hy.positive)
    change x ∘ A.σ + y ∘ A.σ = 0
    rw [tx, ty, add_neg_cancel]
  refine ⟨A.value x, fun z ↦ quiet x hx.positive (tx.trans z), ?_⟩
  intro i
  rcases le_total 0 i with hi | hi
  · refine ⟨i • x, scale hx.positive i hi, ?_, ?_⟩
    · rw [← tx]
      rfl
    rw [map_zsmul, smul_eq_mul]
  refine ⟨(-i) • y, scale hy.positive _ (neg_nonneg.mpr hi), ?_, ?_⟩
  · change (-i) • (y ∘ A.σ) = _
    rw [ty, neg_smul, smul_neg, neg_neg]
  rw [map_zsmul, smul_eq_mul, show A.value y = -A.value x by omega, neg_mul_neg]

theorem forced (quiet : A.Quiet) (tp : A.Can t) (tn : A.Can (-t))
    (sp : A.Can s) (sn : A.Can (-s)) :
    ∃ v w : ℤ, (s = 0 → w = 0) ∧ ∀ i j : ℤ,
      ∀ x, A.Positive x → x ∘ A.σ = i • t + j • s → A.value x = i*v + j*w := by
  obtain ⟨v, _, left⟩ := axis_value quiet tp tn
  obtain ⟨w, wz, right⟩ := axis_value quiet sp sn
  refine ⟨v, w, wz, ?_⟩
  intro i j x hx tx
  obtain ⟨y, hy, ty, vy⟩ := left (-i)
  obtain ⟨z, hz, tz, vz⟩ := right (-j)
  have zero : (x + (y + z)) ∘ A.σ = 0 := by
    change x ∘ A.σ + (y ∘ A.σ + z ∘ A.σ) = 0
    rw [tx, ty, tz, neg_smul, neg_smul, ← neg_add, add_neg_cancel]
  have val := quiet _ (hx.add (hy.add hz)) zero
  rw [map_add, map_add, vy, vz, neg_mul, neg_mul] at val
  omega

end GroupOptimization.GeneralDeltaIP.Packing.HighMotion
