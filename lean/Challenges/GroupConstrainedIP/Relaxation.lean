module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntegerData

/-!
# The unlabelled linear relaxation
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Polyhedra

variable {n : ℕ}

/-- Map the integral right-hand side of (1.1) into the coefficient ring. -/
def intVec (K : Type) [Ring K] (z : Vec ℤ n) : Vec K n := fun j ↦ (z j : K)

/-- Map a displayed rational vector to the ambient field for Corollary E.4. -/
def ratVec (K : Type) [Field K] [CharZero K] (x : Vec ℚ n) : Vec K n := fun j ↦ (x j : K)

end Polyhedra

namespace IP.Instance

open Matrix Polyhedra

variable {p n : ℕ} {G : Type} [AddCommGroup G] (P : Instance p n G)

/-- Corollary 2.4 drops integrality and the label to form a real LP. Rational witnesses
suffice because the polyhedron and objective are rational. A nonempty polyhedron and
each nonempty optimal face contain rational points. An improving recession direction
can be scaled to cost −1, so its defining system also admits a rational solution. -/
def Relaxed (x : Vec ℚ n) : Prop :=
  overQ P.T *ᵥ x = intVec ℚ P.b ∧
    (∀ j l, P.lower j = some l → (l : ℚ) ≤ x j) ∧
    (∀ j u, P.upper j = some u → x j ≤ (u : ℚ))

end IP.Instance

end GroupOptimization
