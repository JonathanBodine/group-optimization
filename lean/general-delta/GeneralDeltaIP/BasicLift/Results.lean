import GeneralDeltaIP.BasicLift.Pivot

/-! # Supported integral lifts after clearing denominators

The chosen pivot can contain columns outside the support. The real
preimage makes their adjugate coefficients vanish. Multiply by the
signed quotient of the factorial by the pivot determinant and scatter
the resulting integers back to their column positions.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    {A : Matrix J (Fin N) ℤ}

omit [DecidableEq J] in
private theorem off_support {F : Finset (Fin N)} {x : Fin N → ℝ} {b : J → ℤ}
    (hx : On F x) (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)))
    {D : Matrix J J ℤ} {i : J} (hz : ∀ j ∈ F, (D * A) i j = 0) :
    (D *ᵥ b) i = 0 := by
  apply Int.cast_injective (α := ℝ)
  refine ((Int.castRingHom ℝ).map_mulVec D b i).trans ?_
  change ((D.map (Int.castRingHom ℝ)) *ᵥ (fun j ↦ (b j : ℝ))) i = _
  rw [← he,realMatrix,mulVec_mulVec,← Matrix.map_mul,Int.cast_zero]
  simp only [mulVec,dotProduct]
  apply sum_eq_zero
  intro j _
  by_cases hj : j ∈ F
  · simp [hz j hj]
  · simp [hx j hj]

theorem basicLift : BasicLift := by
  intro J inst dec N d A h F x b hx he
  obtain ⟨I,hI,outside⟩ := BasicLift.pivot h F
  let D := A.submatrix id I
  have dvd : D.det ∣ (d.factorial : ℤ) :=
    Int.dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hI) (h.bound I))
  obtain ⟨k,hk⟩ := dvd
  let v := k • (D.adjugate *ᵥ b)
  have hv : D *ᵥ v = (d.factorial : ℤ) • b := by
    unfold v
    rw [mulVec_smul,mulVec_mulVec,mul_adjugate,smul_mulVec,
      one_mulVec,hk,mul_comm,mul_smul]
  refine ⟨∑ i, Pi.single (I i) (v i),?_,?_⟩
  · intro j hj
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases hji : j = I i
    · subst j
      have hz : (D.adjugate *ᵥ b) i = 0 := off_support hx he (outside i hj)
      simp [v,hz]
    · exact Pi.single_eq_of_ne hji _
  · rw [← hv,mulVec_sum]
    simp_rw [mulVec_single]
    funext j
    rw [Finset.sum_apply]
    rfl

/-- When no kernel direction is supported on `F`, the lift must agree
with the given preimage scaled by the factorial. -/
theorem lift_independent (h : MaxMinors A d) (F : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ)
    (hx : On F x) (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)))
    (ind : ∀ w : Fin N → ℝ, On F w → realMatrix A *ᵥ w = 0 → w = 0) :
    ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * x i = t := by
  obtain ⟨y,hy,eq⟩ := basicLift A h F x b hx he
  let z : Fin N → ℝ := fun i ↦ y i
  have hz : realMatrix A *ᵥ z = (d.factorial : ℝ) • (fun j ↦ (b j : ℝ)) := by
    funext j
    refine ((Int.castRingHom ℝ).map_mulVec A y j).symm.trans ?_
    simp [eq]
  have unique : (d.factorial : ℝ) • x - z = 0 := by
    refine ind _ ?_ ?_
    · intro i hi
      simp [z,hx i hi,hy i hi]
    · rw [mulVec_sub,mulVec_smul,he,hz,sub_self]
  exact fun i ↦ ⟨y i,congrFun (sub_eq_zero.mp unique) i⟩

end GroupOptimization.GeneralDeltaIP.Gain
