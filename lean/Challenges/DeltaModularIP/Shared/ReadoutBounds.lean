module

public import Challenges.DeltaModularIP.Shared.Readouts

/-!
# Numerical repair bounds for graphic readouts
-/

@[expose] public section

namespace GroupOptimization.DeltaModularIP.GraphicReadouts

/-- Lemma B.8 (Long vectors). The threshold F(n) for a long elementary vector, used for n ≥ 1. -/
def longThreshold (n : ℕ) := (4 * n + 2) * (4 * n + n * (n + 1) / 2 + 4) ^ (n - 1)

/-- Lemma B.9 (Large clean sections). The number m_n of blocks. -/
def blockCount (n : ℕ) := 4 * (n + 1) + (n + 1) * (n + 2) / 2 + 3

/-- Lemma B.9 (Large clean sections). The threshold s_n for the dimension of a
large clean section. -/
def cleanThreshold (n : ℕ) :=
  n + 2 ^ (2 * n + 1) * (4 * (n + 1) + 2 ^ (n + 1) * blockCount n)

/-- Theorem 6.8(2) (Graphic readout). Appendix B.4 bounds the repair of an even relation using the
clean-section and long-vector thresholds of Lemmas B.9 and B.8. -/
def h₀ (n : ℕ) : ℕ :=
  if n = 0 then 0 else n + 3 * cleanThreshold n * longThreshold n

/-- Theorem 6.8(3) (Graphic readout). If k(T,P) ≤ k, the display bound doubles the relation bound.
Here k(T,P) is the minimum rank of a correction to rows of weight at most two, maximized over
coordinate bases. -/
def h₁ (k : ℕ) : ℕ := 2 * h₀ (3 * k)

end GroupOptimization.DeltaModularIP.GraphicReadouts
