import GroupOptimization.Circuits.Pivot

/-!
# Lifting a column-space circuit to integral input coordinates

Paper II, Appendix E and §11. An adjugate column realizes an integral
move in the original variables. Every absolute output coordinate is
the magnitude of an actual maximal minor. The move need not itself
be a primitive generator of the circuit line.
-/

namespace GroupOptimization.Circuits

open Function Matrix Finset

variable {ι : Type} [Fintype ι] {r : ℕ} {A : Matrix ι (Fin r) ℤ}
variable {x : ι → ℝ} {g : ι → ℤ}

omit [Fintype ι] in
theorem cofactor_multiple {f : Fin r → ι} (hf : orderedDet A f ≠ 0)
    {j : Fin r} (hx : x ∈ columns A) (hj : x (f j) ≠ 0) (hz : ∀ k, k ≠ j → x (f k) = 0) :
    realVec (A *ᵥ cofactor A f j) = ((orderedDet A f : ℝ) / x (f j)) • x := by
  apply rows_ext hf _ ((columns A).smul_mem _ hx)
  · intro k
    rw [realVec_apply, cofactor_pivot, Pi.smul_apply, smul_eq_mul]
    by_cases h : k = j
    · subst k
      rw [ite_eq_left rfl, div_mul_cancel₀ _ hj]
    rw [ite_eq_right h, hz k h, mul_zero, Int.cast_zero]
  · rw [realVec_mulVec]
    exact ⟨_, rfl⟩

/-- The lifting statement with exact information about the coordinates. -/
theorem lift_minors (ha : Full A) (hg : Circuit (columns A) g) :
    ∃ (d : Fin r → ℤ) (a : ℝ), 0 < a ∧ realVec (A *ᵥ d) = a • realVec g ∧
      ∀ i, ∃ f, ((A *ᵥ d) i).natAbs = magn A f := by
  obtain ⟨i, hi⟩ := exists_coord hg.elementary.ne
  obtain ⟨f, j, hf, he, hz⟩ := adapted ha hg.elementary hi
  have hj : realVec g (f j) ≠ 0 := he.symm ▸ hi
  let a := (orderedDet A f : ℝ) / realVec g (f j)
  have hn : a ≠ 0 := div_ne_zero (by exact_mod_cast hf) hj
  have hu := cofactor_multiple hf hg.elementary.mem hj hz
  rcases hn.lt_or_gt with h | h
  · refine ⟨-cofactor A f j, -a, neg_pos.mpr h, ?_, fun k ↦ ?_⟩
    · rw [mulVec_neg, neg_smul, show a • realVec g = _ from hu.symm]
      ext k
      simp
    · exact ⟨update f j k, by rw [mulVec_neg, Pi.neg_apply, Int.natAbs_neg, cofactor_image]; rfl⟩
  · exact ⟨cofactor A f j, a, h, hu, fun k ↦ ⟨update f j k, by rw [cofactor_image]; rfl⟩⟩

end GroupOptimization.Circuits
