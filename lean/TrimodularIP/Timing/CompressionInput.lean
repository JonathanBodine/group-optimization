import TrimodularIP.Reduction.Cutoff
import TrimodularIP.Program

/-!
Interface to the signed cost compression algorithm in Proposition 2.3.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Circuits
open scoped Classical

/-- The computational version of compression at the particular cutoff
`12 n²`. The caller supplies the two machine units it has computed.
The input and output cost vectors are allowed arbitrary signed entries.
The bound on the output is independent of the input register width. -/
def TimedCompression : Prop :=
  ∃ (q : ICode) (d e f : ℕ), ∀ {n : ℕ} (w : Vec ℤ n), 0 < n →
    Runs q d e n (.pair (Seed.seed true) (.integerVector w)) fun out ↦
      ∃ c : Vec ℤ n, out = .integerVector c ∧
        (∀ j, (c j).natAbs ≤ 2 ^ ((n+2)^f)) ∧ Preserves w c (cutoff n)

end GroupOptimization.TrimodularIP.Short
