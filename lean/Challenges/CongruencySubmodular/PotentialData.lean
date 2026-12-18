module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Anchored integer potentials and their level sets (Proposition 5.3 and Lemma B.1)
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open Finset GroupSFM

namespace Potentials

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- Proposition 5.3. The family is specified by implications alone. -/
def domain (E : List (Fin n × Fin n)) (hE : E.Nodup) : Description n :=
  ⟨∅, ∅, E, hE⟩

/-- Section 5.2. The j-th level set Xⱼ(φ) consists of vertices of height at least j. -/
def level (φ : Fin n → ℤ) (j : ℤ) := univ.filter fun v ↦ j ≤ φ v

/-- Equation (5.2). The Lovász extension subtracts f(V) at nonpositive levels.
For feasible φ, φ(o) = 0 gives min φ ≤ 0 ≤ max φ. Together with f(∅) = 0
this leaves only the levels min φ < j ≤ max φ. -/
def extension (f : Finset (Fin n) → ℚ) (φ : Fin n → ℤ) : ℚ :=
  ∑ᶠ j : ℤ, if 0 < j then f (level φ j) else f (level φ j) - f univ

/-- Proposition 5.3. The potential vanishes at o, respects all implications and has
the prescribed label. The expression φ v • labels v is the integer multiple φᵥλᵥ. -/
def Feasible (E : List (Fin n × Fin n)) (o : Fin n) (labels : Fin n → G) (r : G)
    (φ : Fin n → ℤ) : Prop :=
  φ o = 0 ∧ (∀ a ∈ E, φ a.1 ≤ φ a.2) ∧ ∑ v, φ v • labels v = r

end Potentials

end GroupOptimization.CongruencySubmodular
