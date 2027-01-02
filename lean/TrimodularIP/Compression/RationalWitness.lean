import TrimodularIP.Compression.WeightCap
import TrimodularIP.Compression.RationalSign

/-! # Mathematical coefficient bound in the second black box of §2.1 -/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Short

open IP GroupConstrainedIP GroupConstrainedIP.Certificates

/-- A rational weight vector has a replacement satisfying the displayed
coefficient bound and preserving both strict signs and all ties.
This existence proof uses the finite test system. The computational
bound of the imported subroutine is recorded in BinaryPrice.lean. -/
theorem rational_witness {n : ℕ} (w : Fin n → ℚ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ u : Fin n → ℤ, (∀ j, (u j).natAbs ≤ 2 ^ (4*n^3) * N ^ (n*(n+2))) ∧
      SameSigns w u N := by
  obtain ⟨v,rfl⟩ := represents w
  obtain ⟨u,hu,hs⟩ := bounded_witness (clearVec v) hN
  exact ⟨u,hu,rational_signs v hs⟩

end GroupOptimization.TrimodularIP.Short
