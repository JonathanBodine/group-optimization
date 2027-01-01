import GeneralDeltaIP.Paper6.ChartLiftOne

/-! # Preserving the two-row triangle layout when clearing private pivots -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign
open scoped Classical

variable {n p k d : ℕ} {V : Type} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}

def pairPivot (I : Fin p → Fin n) : Fin (p+2) → Fin n ⊕ Fin 3 :=
  Fin.cons (.inr 0) (Fin.cons (.inr 1) (Sum.inl ∘ I))

theorem pair_equation (hi : IsUnit (T.submatrix id I).det) (a b : Fin n → ℤ) :
    (layout T a b).submatrix id (pairPivot I) *
      layout (normT T I) (wipe T I a) (wipe T I b) = layout T a b := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ]
  cases j with
  | inl j =>
    cases i using Fin.cases with
    | zero =>
      change 1 * wipe T I a j + (0 * wipe T I b j + ((a ∘ I) ᵥ* normT T I) j) = a j
      rw [zero_mul,zero_add,wipe,Pi.sub_apply,one_mul,sub_add_cancel]
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        change 0 * wipe T I a j + (1 * wipe T I b j + ((b ∘ I) ᵥ* normT T I) j) = b j
        rw [zero_mul,zero_add,one_mul,wipe,Pi.sub_apply,sub_add_cancel]
      | succ i =>
        change 0 * wipe T I a j + (0 * wipe T I b j + (T.submatrix id I * normT T I) i j) = T i j
        rw [zero_mul,zero_add,zero_mul,zero_add,mul_norm hi]
  | inr j =>
    cases i using Fin.cases with
    | zero => fin_cases j <;> simp [layout,pairPivot,portColumns]
    | succ i =>
      cases i using Fin.cases <;> fin_cases j <;> simp [layout,pairPivot,portColumns]

theorem pair_normal (hi : IsUnit (T.submatrix id I).det)
    (tu : (layout T a b).IsTotallyUnimodular)
    (full : LinearIndependent ℚ (rat (twin T a b)).row) :
    (layout (normT T I) (wipe T I a) (wipe T I b)).IsTotallyUnimodular ∧
      LinearIndependent ℚ (rat (twin (normT T I) (wipe T I a) (wipe T I b))).row := by
  have eq := pair_equation hi a b
  have physical := congrArg (fun M ↦ M.submatrix id Sum.inl) eq
  rw [submatrix_mul _ _ _ id _ bijective_id,submatrix_id_id] at physical
  obtain ⟨nz,ind⟩ := factor_full full physical
  exact ⟨factor_tu tu (pairPivot I) nz eq,ind⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
