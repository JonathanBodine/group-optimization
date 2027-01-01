import GeneralDeltaIP.Paper6.ChartsStack

/-! # The dual TU bases of the physical-plus-trace systems -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Finset Matrix Binary Polyhedra PortSign PortMinor PortMap
open scoped Classical

variable {n p k r : ℕ} {T : Mat ℤ p n} {A : Mat ℤ r n} {e : Fin p ⊕ Fin k ≃ Fin n}

private theorem via_transpose {m n : Type} {D : Matrix m n ℤ} (h : Dᵀ.IsTotallyUnimodular) :
    D.IsTotallyUnimodular := by simpa using h.transpose

theorem split_rows :
    rows T A = (T.fromRows A).fromCols ((0 : Mat ℤ p (r+1)).fromRows (marks r)) := by
  ext (i|i) (j|j) <;> rfl

theorem rows_zero (h : T.IsTotallyUnimodular) :
    (rows T (0 : Mat ℤ 0 n)).IsTotallyUnimodular := by
  rw [split_rows]
  have b := h.fromRows_unitlike (B := (0 : Mat ℤ 0 n)) fun _ i ↦ Fin.elim0 i
  apply via_transpose
  rw [Matrix.transpose_fromCols]
  apply b.transpose.fromRows_unitlike
  intro ne i
  refine ⟨ne.some,0,?_⟩
  funext j
  rw [SignType.coe_zero,Pi.single_zero]
  cases j with
  | inl j => rfl
  | inr j => exact Fin.elim0 j

theorem rows_one {a : Fin n → ℤ} (h : (PortSign.append T a).IsTotallyUnimodular) :
    (rows T (Matrix.of ![a])).IsTotallyUnimodular := by
  rw [split_rows]
  have b : (T.fromRows (Matrix.of ![a])).IsTotallyUnimodular := by
    let f : Fin p ⊕ Fin 1 → Fin (p+1) := Sum.elim Fin.succ (fun _ ↦ 0)
    convert h.submatrix f id using 1
    ext (i|i) _
    · rfl
    fin_cases i
    rfl
  apply via_transpose
  rw [Matrix.transpose_fromCols]
  apply b.transpose.fromRows_unitlike
  intro _ i
  fin_cases i
  · refine ⟨Sum.inr 0,1,?_⟩
    funext j
    cases j with
    | inl j => simp
    | inr j => fin_cases j; simp [marks]
  refine ⟨Sum.inr 0,-1,?_⟩
  funext j
  cases j with
  | inl j => simp
  | inr j => fin_cases j; simp [marks]

theorem rows_two {a b : Fin n → ℤ} (h : (layout T a b).IsTotallyUnimodular) :
    (rows T (Matrix.of ![a,b])).IsTotallyUnimodular := by
  let f : Fin p ⊕ Fin 2 → Fin (p+2) := Sum.elim (fun i ↦ i.succ.succ) ![0,(0:Fin (p+1)).succ]
  let s : Fin n ⊕ Fin 3 → ℤˣ := Sum.elim (fun _ ↦ 1) ![1,1,-1]
  have w : (Matrix.of fun i j ↦ ((1:ℤˣ):ℤ) * layout T a b (f i) j * (s j:ℤ)).IsTotallyUnimodular :=
    tu_signs (h.submatrix f id) (fun _ ↦ 1) s
  convert w using 1
  ext (i|i) (j|j)
  · simp [rows,layout,f,s]; rfl
  · simp [rows,layout,f,s,portColumns]
  · fin_cases i <;> simp [rows,layout,f,s] <;> rfl
  fin_cases i <;> fin_cases j <;> simp [rows,layout,f,s,marks,portColumns]

theorem both : Both := by
  intro n p k r T A e h
  refine ⟨kernel_tu h,?_,fun x q ↦ ⟨kernel_iff h x q,row_iff h x q⟩⟩
  cases h.localData with
  | none t _ => exact rows_zero t
  | one _ t _ => exact rows_one t
  | two _ _ t _ => exact rows_two t

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
