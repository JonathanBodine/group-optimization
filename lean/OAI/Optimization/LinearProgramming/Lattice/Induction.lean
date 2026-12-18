import OAI.Optimization.LinearProgramming.Lattice.Radix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The dimension descent for Appendix A. At each step the first nonvanishing
integer test must have the correct sign; zero tests descend to a larger span. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice

open SignType WithLp

variable {p : ℕ}

private def formMap (a : Fin p → ℤ) : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] ℝ where
  toFun x := dotProduct (fun i => (a i : ℝ)) x.ofLp
  map_add' x y := dotProduct_add _ x.ofLp y.ofLp
  map_smul' r x := dotProduct_smul r _ x.ofLp

/-- A short test vanishing on the current span and the new integer direction
vanishes on their enlarged span. -/
theorem annihilates_span_extension (S : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (a z : Fin p → ℤ) (hS : ∀ y ∈ S, dotProduct (fun i => (a i : ℝ)) y.ofLp = 0)
    (hz : dotProduct a z = 0) :
    ∀ y ∈ S ⊔ Submodule.span ℝ {toLp 2 (fun i => (z i : ℝ))},
      dotProduct (fun i => (a i : ℝ)) y.ofLp = 0 := by
  have hKer : S ⊔ Submodule.span ℝ {toLp 2 (fun i => (z i : ℝ))} ≤ LinearMap.ker (formMap a) := by
    apply sup_le (fun y hy => hS y hy)
    apply Submodule.span_le.mpr
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    change (∑ i, (a i : ℝ) * (z i : ℝ)) = 0
    exact_mod_cast hz
  exact fun y hy => hKer hy

end Lattice
end LinearProgramming
end Optimization
end OAI
