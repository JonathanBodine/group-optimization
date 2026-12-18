module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.PotentialData

/-!
# Proposition 5.3. Minimization over integer potentials
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open Finset GroupSFM GroupSFM.Machine

namespace Potentials

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

/-- Proposition 5.3. The algorithm distinguishes three cases, returning a minimizer
in the finite case. -/
inductive Status (n : ℕ) where
  | infeasible
  | unbounded
  | optimal (φ : Fin n → ℤ)

/-- Proposition 5.3. A Boolean reports infeasibility or unboundedness. A vector
gives the exact signed binary height at each vertex, even when all oracle values vanish. -/
def output : Status n → Value
  | .infeasible => .bit false
  | .unbounded => .bit true
  | .optimal φ => .vec n fun v ↦ .signedBinary (φ v)

/-- Proposition 5.3. Unboundedness means that every rational threshold can be beaten.
The span bound is existential. Pairwise differences express max ψ − min ψ ≤ m − 1. -/
def Correct (E : List (Fin n × Fin n)) (o : Fin n) (labels : Fin n → G) (r : G)
    (f : Finset (Fin n) → ℚ) : Status n → Prop
  | .infeasible => ∀ φ, ¬ Feasible E o labels r φ
  | .unbounded => ∀ q : ℚ, ∃ φ, Feasible E o labels r φ ∧ extension f φ < q
  | .optimal φ =>
    Feasible E o labels r φ ∧
    (∀ ψ, Feasible E o labels r ψ → extension f φ ≤ extension f ψ) ∧
    ∃ ψ, Feasible E o labels r ψ ∧ extension f ψ = extension f φ ∧
      ∀ u v, ψ u - ψ v ≤ (↑(Fintype.card G - 1) : ℤ)

/-- Proposition 5.3. Explicit inputs are the fixed addition table, labels, target,
fixed vertex o and arcs. The algorithm accesses f only through its oracle. -/
def input (e : Fin (Fintype.card G) ≃ G) (E : List (Fin n × Fin n)) (o : Fin n)
    (labels : Fin n → G) (r : G) : Value :=
  .pair (.pair (.fixedTable e) (.pair (.labels e labels) (.groupIndex e r)))
    (.pair (.idx o.val) (.ofList .endpoints E))

end Potentials

/-- Proposition 5.3 (Minimization over integer potentials). For fixed G one can
minimize the extension over anchored feasible potentials in deterministic strongly
polynomial time, detecting infeasibility and unboundedness. A finite optimum admits
a minimizer of span at most |G| − 1. -/
theorem integerPotentials (G : Type) [AddCommGroup G] [Fintype G]
    (e : Fin (Fintype.card G) ≃ G) :
    ∃ (p : Code) (c b : ℕ), ∀ (n : ℕ) (E : List (Fin n × Fin n)) (hE : E.Nodup)
      (o : Fin n) (f : Finset (Fin n) → ℚ),
      let D := Potentials.domain E hE
      SubmodularOn D.family f → f ∅ = 0 → ∀ (labels : Fin n → G) (r : G),
        ∃ (t : Cost) (a : Potentials.Status n),
          Exec (D.oracle f) p (Potentials.input e E o labels r) t (Potentials.output a) ∧
          Potentials.Correct E o labels r f a ∧
          -- Count the vertices and implication arcs, with a shift of two for the polynomial.
          let s := 2 + n + E.length
          -- There are no input registers, so t.seen gives the largest external width.
          t.time ≤ s ^ c ∧ t.bits ≤ (s + t.seen) ^ b := by
  sorry

end GroupOptimization.CongruencySubmodular
