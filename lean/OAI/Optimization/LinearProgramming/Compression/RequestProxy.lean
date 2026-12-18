import OAI.Optimization.LinearProgramming.Compression.RequestFamily
import OAI.Optimization.LinearProgramming.Compression.CommitOracle

/-! Building request rows using the sign computations on the finite list of magnitudes.
Only a reduced basis of the finite rational graph matrix is required from LLL. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open scoped BigOperators

/-- The proxy of one positive scalar magnitude, shared by all requests using it. -/
noncomputable def requestMagnitudeProxy (fuel k : ℕ) (m : ℚ) : ℝ :=
  logProxyValue k m (logProxyNumerator fuel k m)

/-- Strict-negative affine comparison on the currently listed minor magnitudes. -/
def requestMagnitudeNegative {d : ℕ} (fuel k : ℕ) (mag : Fin d → ℚ) (z : Fin d → ℤ) (c : ℤ) : Bool :=
  decide (logProxySign fuel k c z mag = .lt)

theorem requestMagnitudeNegative_correct {d : ℕ} (fuel k : ℕ) (mag : Fin d → ℚ)
    (hm : ∀ i, 0 < mag i) (z : Fin d → ℤ) (c : ℤ) :
    requestMagnitudeNegative fuel k mag z c = true ↔
      requestForm (fun i => requestMagnitudeProxy fuel k (mag i)) z + c < 0 := by
  rw [requestMagnitudeNegative, decide_eq_true_eq, logProxySign_correct fuel k c z mag hm]
  let v := requestForm (fun i => requestMagnitudeProxy fuel k (mag i)) z
  change (if c + v < 0 then Ordering.lt else if 0 < c + v then .gt else .eq) = .lt ↔ v + c < 0
  rw [add_comm v]
  split_ifs <;> simp_all

/-- A function computing reduced rational rows of the stated graph matrix. -/
abbrev GraphRowReducer :=
  ∀ n : ℕ, (Fin (n+1) → ℚ) → Fin (n+1) → Fin ((n+1)+1) → ℚ

/-- The actual postconditions from ordinary rational LLL applied to graph input rows. -/
structure CorrectGraphRowReducer (reduce : GraphRowReducer) : Prop where
  spec : ∀ n (w : Fin (n+1) → ℚ),
    LinearIndependent ℝ (fun i => requestRealRow (reduce n w i)) ∧
    OAI.Optimization.LinearProgramming.Lattice.LLLReduced (fun i => requestRealRow (reduce n w i)) ∧
    Submodule.span ℤ (Set.range (reduce n w)) = Submodule.span ℤ (Set.range (requestInputRows w))

variable {ι : Type*} [LinearOrder ι]

end Compression
end LinearProgramming
end Optimization
end OAI
