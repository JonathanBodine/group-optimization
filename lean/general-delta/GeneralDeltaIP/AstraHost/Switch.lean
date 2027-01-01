import GeneralDeltaIP.AstraHost.Signs

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Replacing selected pivot columns by the intersection basis -/

open findingSeparation_aux_search

variable {p n k : ℕ} {A : Mat ℤ p n}

def slots (s : Fin k → Fin p) := (1 : Mat ℤ p p).submatrix id s

theorem slots_mul {I : Type} (M : Matrix I (Fin p) ℤ) (s : Fin k → Fin p) :
    M * slots s = M.submatrix id s :=
  mul_submatrix_one (Equiv.refl _) s M

theorem mul_slots {I : Type} (M : Matrix (Fin p) I ℤ) (s : Fin k → Fin p) :
    (slots s)ᵀ * M = M.submatrix s id := by
  apply Matrix.transpose_injective
  rw [transpose_mul,transpose_transpose,slots_mul]
  rfl

theorem slots_id {s : Fin k → Fin p} (hs : Function.Injective s) : (slots s)ᵀ * slots s = 1 := by
  rw [mul_slots]
  exact submatrix_one (α := ℤ) s hs

namespace Replace

variable (F : Chart A k)

abbrev s := F.basis.row
abbrev U := Pivots.basis F
abbrev E := slots (s F)

def C := 1 + (U F - E F) * (E F)ᵀ
def N := 1 + (E F - U F) * Pivots.project F

theorem sin (tu : A.IsTotallyUnimodular) : Function.Injective (s F) := by
  intro i j h
  by_contra ne
  exact (F.basis.invert tu).ne_zero (det_zero_of_row_eq ne (by ext; simp [Resign.Basis.block,s] at h ⊢; rw [h]))

theorem jin (tu : A.IsTotallyUnimodular) : Function.Injective F.I := by
  intro i j h
  by_contra ne
  exact (F.basis.invert tu).ne_zero (det_zero_of_column_eq ne (by simp [Resign.Basis.block,h]))

theorem rewires (tu : A.IsTotallyUnimodular) : C F * E F = U F := by
  rw [C,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,slots_id (sin F tu),Matrix.mul_one,add_sub_cancel]

theorem unchanged {i : Fin p} (h : i ∉ Set.range (s F)) : (C F).col i = (1 : Mat ℤ p p).col i := by
  have z : (E F)ᵀ.col i = 0 := by
    ext j
    simp [E,slots,show s F j ≠ i from fun e ↦ h ⟨j,e⟩]
  rw [C,col_add,Pi.add_apply,col_mul_eq_mulVec_col,z,mulVec_zero,add_zero]

theorem inverse (tu : A.IsTotallyUnimodular) : N F * C F = 1 := by
  have pc : Pivots.project F * C F = (E F)ᵀ := by
    have pu : Pivots.project F * U F = 1 := representingSeparation_aux_pivots_inverse tu F
    have h : Pivots.project F * E F * (E F)ᵀ = Pivots.project F := by
      have he : Pivots.project F = F.basis.block⁻¹ * (E F)ᵀ := by
        simp [Pivots.project,E,slots,s]
      rw [he,Matrix.mul_assoc _ (E F)ᵀ,slots_id (sin F tu),Matrix.mul_one]
    rw [C,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_sub,pu,Matrix.sub_mul,Matrix.one_mul,h,add_sub_cancel]
  rw [N,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,pc,C,add_assoc,← Matrix.add_mul,sub_add_sub_cancel,sub_self,Matrix.zero_mul,add_zero]

theorem unit (tu : A.IsTotallyUnimodular) : IsUnit (C F).det :=
  isUnit_det_of_left_inverse (inverse F tu)

theorem reverse (tu : A.IsTotallyUnimodular) : C F * N F = 1 :=
  mul_eq_one_comm.mp (inverse F tu)

theorem normalize (tu : A.IsTotallyUnimodular) : N F * U F = E F := by
  rw [← rewires F tu,← Matrix.mul_assoc,inverse F tu,Matrix.one_mul]

theorem mixed (tu : A.IsTotallyUnimodular) : N F * A = E F * Pivots.normalized F := by
  rw [← normalize F tu,Matrix.mul_assoc]
  exact congrArg (N F * ·) (Pivots.representingSeparation_aux_reconstruct F tu).symm

end Replace

def tip (hk : k ≤ 2) : Fin k → Fin (width k) := Fin.castLE (by interval_cases k <;> decide)

theorem tri_units (hk : k ≤ 2) (t : Bool) : (tri t k).submatrix id (tip hk) = 1 := by
  interval_cases k
  · ext i; exact i.elim0
  · rfl
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem from_units {I J : Type} (B : Matrix (Fin p) I ℤ) (V : Matrix (Fin p) J ℤ)
    (h : ∀ i, ∃ j, B.col j = V.col i) : ∃ f : J → I, B.submatrix id f = V := by
  choose f hf using h
  exact ⟨f,by ext i j; exact congrFun (hf j) i⟩

theorem change_pivot {I : Type} (V : Matrix (Fin p) I ℤ) (C N : Mat ℤ p p)
    (tu : V.IsTotallyUnimodular) (e : N * C = 1) (h : ∀ i, ∃ j, V.col j = C.col i) :
    (N * V).IsTotallyUnimodular ∧ ∃ J : Fin p → I, (N * V).submatrix id J = 1 := by
  obtain ⟨J,rfl⟩ := from_units V C h
  refine ⟨?_,J,e⟩
  rw [← inv_eq_left_inv e]
  apply tu_basis_coordinates _ _ _ (isUnit_det_of_left_inverse e)
  have f : (V.submatrix id J).fromCols V = V.submatrix id (Sum.elim J id) := by
    ext i (j|j) <;> rfl
  rw [f]
  exact tu.submatrix _ _

end GroupOptimization.GeneralDeltaIP.Astra.Host
