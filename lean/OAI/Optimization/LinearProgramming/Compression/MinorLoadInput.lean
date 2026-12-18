import OAI.Optimization.LinearProgramming.Compression.MinorLoadData
import OAI.Optimization.LinearProgramming.Compression.MinorOrder
import Mathlib.Logic.Equiv.Fin.Basic

/-! The loader view for a request selecting either of two contiguous input matrices. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace MinorLoad

open RAM

variable {K : Type*}

/-- A row-major matrix entry, with zero outside the input. -/
def matrixCell [Zero K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (a : ℕ) : K :=
  if h : a < m*n then
    let ij := finProdFinEquiv.symm (⟨a,h⟩ : Fin (m*n))
    A ij.1 ij.2
  else 0

theorem matrixCell_at [Zero K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) :
    matrixCell A (i.val*n+j.val) = A i j := by
  have h := flat_lt i.isLt j.isLt
  rw [matrixCell, dite_eq_left h]
  have hi : (⟨i.val*n+j.val,h⟩ : Fin (m*n)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*n+j.val = j.val+n*i.val
    ac_rfl
  simp [hi]

def pairLayout {rD rE n : ℕ} (D : Matrix (Fin rD) (Fin n) K) (E : Matrix (Fin rE) (Fin n) K) :
    PairMinorIndex rD rE n → Layout K
  | .inl ⟨k,row,col⟩ => {
      m := rD, n := n, k := k.val, src := 7, dst := 7 + (rD+rE)*n,
      rowArray := 16, colArray := 16+k.val, matrix := D, row := row, col := col,
      src_pos := by decide, disjoint := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) 7,
      rowArray_ge := le_rfl, colArray_ge := Nat.le_add_right .. }
  | .inr ⟨k,row,col⟩ => {
      m := rE, n := n, k := k.val, src := 7+rD*n, dst := 7 + (rD+rE)*n,
      rowArray := 16, colArray := 16+k.val, matrix := E, row := row, col := col,
      src_pos := by omega, disjoint := by rw [Nat.add_mul, Nat.add_assoc],
      rowArray_ge := le_rfl, colArray_ge := Nat.le_add_right .. }

end MinorLoad
end Compression
end LinearProgramming
end Optimization
end OAI
