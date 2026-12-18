import OAI.Optimization.LinearProgramming.PriceGame.MarketPotentialsCost
import Mathlib.Data.Rat.Floor

/-! Integer-grid Bellman witnesses. Numeric decisions in the inner loop use signed bit circuits
on the scaled score and the cached path length. Vertex and edge indices follow input order. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Market
namespace Grid

open Quiver Potentials

/-- The integer coordinate of an exactly representable price, in units of `1 / D`. -/
def coordinate (D : ℕ) (q : ℚ) : ℤ := ⌊(D : ℚ)*q⌋

theorem coordinate_cast {D : ℕ} {q : ℚ} (h : NumberBounds.OnGrid D q) :
    ((coordinate D q : ℤ) : ℚ) = (D : ℚ)*q := by
  obtain ⟨z, hz⟩ := h
  simp [coordinate, hz]

theorem coordinate_add {D : ℕ} {q r : ℚ} (hq : NumberBounds.OnGrid D q)
    (hr : NumberBounds.OnGrid D r) : coordinate D (q+r) = coordinate D q + coordinate D r := by
  apply (Int.cast_injective (α := ℚ))
  rw [Int.cast_add, coordinate_cast hq, coordinate_cast hr, coordinate_cast (hq.add hr), mul_add]

variable {V : Type*} [Quiver V]

variable (w : ∀ {a b : V}, (a ⟶ b) → ℚ) (r : V → ℚ)

variable {n : ℕ} (index : V ≃ Fin n)
variable {W : ℕ} (costWords : ∀ {a b : V}, (a ⟶ b) → BitVec W) (rewardWords : V → BitVec W)
variable (out : (a : V) → List (Σ j : V, a ⟶ j))

/-- Explicit positive-denominator conversion of the original reduced rational input. -/
def scaleInput (D : ℕ) (q : ℚ) : ℤ := q.num * (D/q.den : ℕ)

theorem scaleInput_eq {D : ℕ} (hD : 0 < D) {q : ℚ} (hg : NumberBounds.OnGrid D q) :
    scaleInput D q = coordinate D q := by
  have hdiv := (NumberBounds.grid_iff_den_dvd hD q).mp hg
  have hfactor : ((D/q.den : ℕ) : ℚ) * q.den = D := by exact_mod_cast Nat.div_mul_cancel hdiv
  have hnum : (q.num : ℚ) = q*q.den := (div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp q.num_div_den
  apply (Int.cast_injective (α := ℚ))
  simp only [scaleInput, Int.cast_mul, Int.cast_natCast, coordinate_cast hg, hnum]
  rw [← hfactor]
  ring

end Grid
end Market
end PriceGame
end LinearProgramming
end Optimization
end OAI
