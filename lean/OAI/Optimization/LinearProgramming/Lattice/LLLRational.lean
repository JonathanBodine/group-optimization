import OAI.Optimization.LinearProgramming.Lattice.OracleRows

/-! Clearing a common denominator before integer lattice reduction (Appendix A). -/

open Finset
open scoped BigOperators

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice

theorem denominator_dvd_matrixDenominator {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℚ)
    (i : Fin p) (j : Fin n) : (A i j).den ∣ matrixDenominator A :=
  (Finset.dvd_prod_of_mem (fun k => (A i k).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun l => ∏ k, (A l k).den) (Finset.mem_univ i))

theorem integralRows_spec {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℚ)
    (i : Fin p) (j : Fin n) :
    (integralRows A i j : ℚ) = (matrixDenominator A : ℚ) * A i j := by
  have hdiv := Nat.div_mul_cancel (denominator_dvd_matrixDenominator A i j)
  have hq : (A i j).den ≠ 0 := (A i j).den_nz
  rw [← Rat.num_div_den (A i j)]
  unfold integralRows
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast hq)]
  have h : ((matrixDenominator A / (A i j).den : ℕ) : ℚ) * ((A i j).den : ℚ) =
      matrixDenominator A := by exact_mod_cast hdiv
  calc
    _ = (A i j).num * (((matrixDenominator A / (A i j).den : ℕ) : ℚ) * ((A i j).den : ℚ)) := by ring
    _ = _ := by rw [h, mul_comm]

end Lattice
end LinearProgramming
end Optimization
end OAI
