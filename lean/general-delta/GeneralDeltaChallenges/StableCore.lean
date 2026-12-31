import GeneralDeltaChallenges.StableLP
import GeneralDeltaChallenges.WalkLP

/-! # Persistency of integral coordinates of a fractional stable set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax

open Finset
open scoped Classical

variable {V : Type}

def mask (w : V → ℤ) (T : Finset V) (i : V) := if i ∈ T then w i else 0

variable [Fintype V]

def ones (x : V → ℚ) : Finset V := univ.filter fun i ↦ x i = 1

def core (x : V → ℚ) : Finset V := univ.filter fun i ↦ 0 < x i ∧ x i < 1

/-- One can fix all integral coordinates without losing the best
independent set value. The remaining optimum is priced by edges
entirely inside the fractional set. -/
structure CoreFacts (G : Graph V) (A : Finset V) (w : V → ℤ) (x : V → ℚ) : Prop where
  core_sub : core x ⊆ A
  ones_sub : ones x ⊆ A
  disjoint : Disjoint (ones x) (core x)
  supported : Supported G (core x) (mask w (core x))
  extend : ∀ S ⊆ core x, Independent G S → Independent G (ones x ∪ S)
  bound : ∀ Y ⊆ A, Independent G Y →
    (∑ i ∈ Y, w i) ≤ (∑ i ∈ ones x, w i) + ∑ i ∈ Y ∩ core x, w i
  value : profit w x = ((∑ i ∈ ones x, w i : ℤ) : ℚ) +
    ((∑ i ∈ core x, w i : ℤ) : ℚ) / 2

def Persistent : Prop :=
  ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ)
    (x : V → ℚ) (μ : V → V → ℚ),
    Optimal G A w x → Prices G A w x μ → CoreFacts G A w x

end GroupOptimization.GeneralDeltaIP.Stable.Relax
