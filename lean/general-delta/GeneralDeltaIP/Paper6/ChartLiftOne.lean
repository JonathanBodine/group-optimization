import GeneralDeltaIP.Paper6.ChartLiftPivot

/-! # Clearing a single port by private pivots -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign
open scoped Classical

variable {n p k d : ℕ} {V : Type} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}

def edgeMat (T : Mat ℤ p n) (a : Fin n → ℤ) :=
  (PortSign.append T a).fromCols (Matrix.of fun i (_ : Fin 1) ↦ (Pi.single 0 (1 : ℤ) : Fin (p+1) → ℤ) i)

def edgePivot (I : Fin p → Fin n) : Fin (p+1) → Fin n ⊕ Fin 1 :=
  Fin.cons (.inr 0) (Sum.inl ∘ I)

theorem edge_tu (h : (PortSign.append T a).IsTotallyUnimodular) :
    (edgeMat T a).IsTotallyUnimodular := by
  apply (transpose_isTotallyUnimodular_iff _).mp
  rw [edgeMat,transpose_fromCols]
  apply h.transpose.fromRows_unitlike
  exact fun _ _ ↦ ⟨0,1,rfl⟩

theorem edge_equation (hi : IsUnit (T.submatrix id I).det) (a : Fin n → ℤ) :
    (edgeMat T a).submatrix id (edgePivot I) * edgeMat (normT T I) (wipe T I a) = edgeMat T a := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  cases j with
  | inl j =>
    cases i using Fin.cases with
    | zero =>
      change 1 * wipe T I a j + ((a ∘ I) ᵥ* normT T I) j = a j
      rw [wipe,Pi.sub_apply,one_mul,sub_add_cancel]
    | succ i =>
      have z : (edgeMat T a) i.succ (.inr 0) = 0 := by simp [edgeMat]
      change (edgeMat T a) i.succ (.inr 0) * _ + (T.submatrix id I * normT T I) i j = T i j
      rw [z,zero_mul,zero_add,mul_norm hi]
  | inr j =>
    simp [edgeMat,edgePivot]

theorem edge_normal (hi : IsUnit (T.submatrix id I).det)
    (tu : (PortSign.append T a).IsTotallyUnimodular)
    (full : LinearIndependent ℚ (rat (PortSign.append T a)).row) :
    (PortSign.append (normT T I) (wipe T I a)).IsTotallyUnimodular ∧
      LinearIndependent ℚ (rat (PortSign.append (normT T I) (wipe T I a))).row := by
  have eq := edge_equation hi a
  have physical := congrArg (fun M ↦ M.submatrix id Sum.inl) eq
  rw [submatrix_mul _ _ _ id _ bijective_id,submatrix_id_id] at physical
  obtain ⟨nz,ind⟩ := factor_full full physical
  exact ⟨(factor_tu (edge_tu tu) (edgePivot I) nz eq).submatrix id Sum.inl,ind⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
