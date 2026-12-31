import GeneralDeltaChallenges.ExportRegular
import GeneralDeltaIP.CircuitStep.Results

/-! # Fundamental circuits of an integral pivot

Eliminating one nonpivot column against a unimodular pivot gives an
integral kernel vector. A conformal circuit through its unit coordinate
agrees there, so the difference is supported on the independent pivot.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Export

open Matrix Finset Circuits
open TrimodularIP.Toolkit (null_iff)

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {I : Fin h → Fin N}

private def scatter (I : Fin h → Fin N) (v : Fin h → ℤ) : Fin N → ℤ :=
  ∑ i, Pi.single (I i) (v i)

private theorem scatter_zero (v : Fin h → ℤ) {j : Fin N} (hj : j ∉ Set.range I) :
    scatter I v j = 0 := by
  rw [scatter, Finset.sum_apply]
  exact sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne (fun he ↦ hj ⟨i, he.symm⟩) _

private theorem mul_scatter (P : Matrix (Fin r) (Fin N) ℤ) (v : Fin h → ℤ) :
    P *ᵥ scatter I v = P.submatrix id I *ᵥ v := by
  rw [scatter, mulVec_sum]
  simp_rw [mulVec_single]
  funext i
  rw [Finset.sum_apply]
  rfl

private theorem supported_zero (hi : Function.Injective I) [Invertible (M.submatrix id I)]
    (x : Fin N → ℤ) (ker : M *ᵥ x = 0) (off : ∀ i, i ∉ Set.range I → x i = 0) :
    x = 0 := by
  have hx : scatter I (x ∘ I) = x := by
    funext j
    by_cases hj : j ∈ Set.range I
    · obtain ⟨i, rfl⟩ := hj
      rw [scatter, Finset.sum_apply, sum_eq_single i]
      · simp
      · exact fun b _ ne ↦ Pi.single_eq_of_ne (fun he ↦ ne (hi he.symm)) _
      · simp
    rw [scatter_zero _ hj, off j hj]
  have hz : x ∘ I = 0 := by
    have he := congrArg (fun y ↦ ⅟(M.submatrix id I) *ᵥ y) ker
    change ⅟(M.submatrix id I) *ᵥ M *ᵥ x = ⅟(M.submatrix id I) *ᵥ 0 at he
    rw [← hx, mul_scatter, mulVec_mulVec, invOf_mul_self, one_mulVec, mulVec_zero] at he
    exact he
  rw [← hx, hz]
  simp [scatter]

theorem fundamental (tu : M.IsTotallyUnimodular) (hi : Function.Injective I)
    [Invertible (M.submatrix id I)] {j : Fin N} (hj : j ∉ Set.range I)
    (P : Matrix (Fin r) (Fin N) ℤ) :
    ∃ z, Circuit (null M) z ∧
      P *ᵥ z = P.col j - (P.submatrix id I * ⅟(M.submatrix id I)) *ᵥ M.col j := by
  let v := ⅟(M.submatrix id I) *ᵥ M.col j
  let z := Pi.single j (1 : ℤ) - scatter I v
  have hz : z j = 1 := by simp [z, scatter_zero _ hj]
  have ker : M *ᵥ z = 0 := by
    unfold z
    rw [mulVec_sub, mulVec_single, mul_scatter]
    simp [v, mulVec_mulVec]
  obtain ⟨q, hq, hc, pos⟩ := Gain.positive_conformal_circuit tu ker
    (w := Pi.single j 1) (by simp [hz])
  have bounds := Gain.conformal_circuit_bounds tu hq hc
  have eq : q - z = 0 := by
    apply supported_zero (M := M) hi
    · rw [mulVec_sub, ker, null_iff.mp hq.elementary.mem, sub_self]
    intro i h
    have hb := bounds i
    by_cases e : i = j
    · subst i
      simp [hz] at pos hb ⊢
      omega
    have he : z i = 0 := by simp [z, e, scatter_zero _ h]
    simp [he] at hb ⊢
    omega
  refine ⟨z, sub_eq_zero.mp eq ▸ hq, ?_⟩
  simp [z, mulVec_sub, mulVec_single, mul_scatter, v, mulVec_mulVec]

end GroupOptimization.GeneralDeltaIP.Flow.Export
