import GeneralDeltaChallenges.FlowEqualitySkew
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The reciprocal normalization of the two port classes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {K : Type} [Field K] {w : ℕ}

def scale (s : K) (d : Bool) := if d then s else 1

def scales (s : K) (w : ℕ) : Matrix (Port w) (Port w) K :=
  diagonal fun i ↦ scale s i.1

def residual (A B : Matrix (Port w) (Port w) K) (s : K) :=
  s • A - scales s w * B * scales s w

def principal (A : Matrix (Port w) (Port w) K) (d : Bool) :=
  A.submatrix (Prod.mk d) (Prod.mk d)

def ResponseRank : Prop :=
  ∀ {K J : Type} [Field K] [Fintype J] {w h : ℕ}
    (A : J → Matrix (Port w) (Port w) K) (e i : J) (P : List (Probe w K)),
    Fintype.card J ≤ h → P.length ≤ 4*h →
    (∀ M, Test Prod.fst M → M.length ≤ 4 →
      (∀ x ∈ M, Free (fun j ↦ block (A j)) P x) →
      pf (block (A e)) M = pf (block (A i)) M) →
    (∀ d, 8*h*h < (principal (A e) d).rank) →
    ∃ s : K, s ≠ 0 ∧ (residual (A e) (A i) s).rank ≤ 16*h*h

end GroupOptimization.GeneralDeltaIP.Flow.Equality
