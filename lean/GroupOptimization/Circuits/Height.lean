import GroupOptimization.Circuits.Frames

/-!
# Normalized maximal minors are intrinsic

Paper II, §10. Two integral column bases for the same subspace have
proportional maximal minors. Cross multiplication against one reference
minor avoids rational index calculations, including for unsaturated bases.
-/

namespace GroupOptimization.Circuits

open Matrix Module

variable {ι : Type} [Fintype ι] {r s : ℕ} {U : Submodule ℝ (ι → ℝ)}
variable {A B : Matrix ι (Fin r) ℤ}

omit [Fintype ι] in
theorem cross_minors (hs : columns B ≤ columns A) (f g : Fin r → ι) :
    orderedDet B f * orderedDet A g = orderedDet A f * orderedDet B g := by
  obtain ⟨M, hM⟩ := factor hs
  have aux (j : Fin r → ι) :
      (orderedDet B j : ℝ) = orderedDet A j * M.det := by
    rw [cast_orderedDet, cast_orderedDet, hM, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id, det_mul]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, Int.cast_mul, aux, aux]
  ring

theorem same_height (ha : Full A) (hb : Full B) (hs : columns B = columns A) :
    height A = height B := by
  obtain ⟨f, hf⟩ := full_iff.mp ha
  obtain ⟨g, hg⟩ := full_iff.mp hb
  have hne : orderedDet B f ≠ 0 := by
    intro hz
    exact mul_ne_zero hf hg ((cross_minors hs.le f g).symm.trans (by rw [hz, zero_mul]))
  have aux (j : Fin r → ι) : magn B f * magn A j = magn A f * magn B j := by
    simpa only [magn, Int.natAbs_mul] using congrArg Int.natAbs (cross_minors hs.le f j)
  exact normalizedMax_eq (Int.natAbs_ne_zero.mpr hne) (Int.natAbs_ne_zero.mpr hf)
    (fun j _ ↦ ⟨j, aux j⟩) (fun j _ ↦ ⟨j, aux j⟩)

/-- Characterize the normalized minor bound by all integral column bases. -/
def heights (U : Submodule ℝ (ι → ℝ)) : Set ℕ :=
  {h | ∃ (k : ℕ) (M : Matrix ι (Fin k) ℤ), Full M ∧ columns M = U ∧ height M = h}

/-- Paper II's μ on rational subspaces. The defining set is a singleton there. -/
noncomputable def mu (U : Submodule ℝ (ι → ℝ)) : ℕ := sSup (heights U)

theorem Full.heights_eq (ha : Full A) : heights (columns A) = {height A} := by
  ext n
  constructor
  · rintro ⟨k, M, hm, hs, rfl⟩
    have hdim : k = r := by rw [← hm.dim, hs, ha.dim]
    subst k
    exact (same_height ha hm hs).symm
  · rintro rfl
    exact ⟨r, A, ha, rfl, rfl⟩

theorem Full.mu_eq (ha : Full A) : mu (columns A) = height A := by
  rw [mu, ha.heights_eq, csSup_singleton]

end GroupOptimization.Circuits
