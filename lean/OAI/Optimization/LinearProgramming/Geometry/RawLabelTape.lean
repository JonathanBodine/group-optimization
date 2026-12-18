import OAI.Optimization.LinearProgramming.Geometry.LabelBuffers
import Mathlib.Data.List.OfFn

/-! A scalar-only tape consisting of D in row-major order, then E, then one price per entry. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry
namespace LabelInput

open RAM Matrix
variable {K : Type} {r s n : ℕ}

def matrixWords (D : Matrix (Fin r) (Fin n) K) : List K := List.ofFn fun j : Fin (r*n) =>
  D (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] theorem matrixWords_length (D : Matrix (Fin r) (Fin n) K) : (matrixWords D).length=r*n := by simp [matrixWords]

theorem matrixWord_lt (a : Fin r) (b : Fin n) : a.val*n+b.val<r*n := calc
  _ < a.val*n+n := Nat.add_lt_add_left b.isLt _
  _ = (a.val+1)*n := by ring
  _ ≤ r*n := Nat.mul_le_mul_right n a.isLt

theorem matrixWords_get (D : Matrix (Fin r) (Fin n) K) (a : Fin r) (b : Fin n) :
    (matrixWords D)[a.val*n+b.val]?=some (D a b) := by
  have hlt := matrixWord_lt a b
  have eq : (⟨a.val*n+b.val,hlt⟩ : Fin (r*n))=finProdFinEquiv (a,b) := by
    apply Fin.ext; change a.val*n+b.val=b.val+n*a.val; ac_rfl
  unfold matrixWords
  rw [List.getElem?_ofFn, dite_eq_left hlt,eq]
  simp only [Equiv.symm_apply_apply]

end LabelInput
end Geometry
end LinearProgramming
end Optimization
end OAI
