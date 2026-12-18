module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Theorem 1.1. Congruence-constrained minimization
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine

variable {G : Type*} [AddCommGroup G] [Fintype G] {n : ℕ}

/-- Theorem 1.1. The program sees the description of L and the labels in vertex order.
The table is fixed by the numbering e of G. No target is supplied. -/
def minimizationInput (e : Fin (Fintype.card G) ≃ G) (D : Description n) (labels : Fin n → G) :
    Value :=
  .pair D.input (.pair (.fixedTable e) (.labels e labels))

/-- Theorem 1.1. One entry for each r in the fixed order of G gives opt(r) and,
when finite, a minimizing set. The empty reply represents +∞. -/
def allOptima (e : Fin (Fintype.card G) ≃ G) (a : G → Reply (Fin n) ℚ) : Value :=
  .vec (Fintype.card G) fun i ↦ .minimumReply (a (e i))

/-- Theorem 1.1 (Congruence-constrained minimization). For fixed G a deterministic
strongly polynomial program finds the minimum and a minimizer simultaneously for
every attainable label and reports +∞ otherwise. It queries only members of L
and costs at most (2 + |V| + |E|)^(c m) for an absolute constant c. -/
theorem minimization :
    ∃ c : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (e : Fin (Fintype.card G) ≃ G), ∃ (p : Code) (b : ℕ),
      ∀ (n : ℕ) (D : Description n) (f : Finset (Fin n) → ℚ), SubmodularOn D.family f →
      ∀ labels : Fin n → G, ∃ (t : Cost) (a : G → Reply (Fin n) ℚ),
        Exec (D.oracle f) p (minimizationInput e D labels) t (allOptima e a) ∧
        (∀ r, Answer (fiber D.family labels r) f (a r)) ∧
        let s := 2 + n + D.arcs.length
        t.time ≤ s ^ (c * Fintype.card G) ∧
        -- The explicit input has no rational registers, so the external width bound is t.seen.
        t.bits ≤ (s + t.seen) ^ b := by
  sorry

end GroupOptimization.CongruencySubmodular
