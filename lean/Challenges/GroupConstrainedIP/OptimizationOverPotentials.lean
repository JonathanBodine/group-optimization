module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.Lemmas.TableData

/-!
# Theorem 6.1. Optimization over potentials
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {n e k m : ℕ}

/-- Section 6.3. The anchor is zero and is omitted on the tape, including when it is
the only vertex. The selected traces and labels follow in table order. -/
def potentialOutput (g : Fin m ≃ G) (a : Fin n) (φ : Fin n → ℤ) (X : TableAssignment G e k) :=
  tableOutput g ((List.ofFn φ).eraseIdx a.val).get X

/-- Theorem 6.1. Return a cheapest labelled assignment or report infeasibility.
Read the success bit before the assignment. The predicate levels describes the permitted potentials. -/
def PotentialOptimum (g : Fin m ≃ G) (P : TableGraph G n e k) (a : Fin n)
    (levels : (Fin n → ℤ) → Prop) (out : Value) : Prop :=
  let F := fun φ X ↦ levels φ ∧ Labelled P (.inr a) φ X
  (out = noResult ∧ ∀ φ X, ¬F φ X) ∨
    ∃ φ X, out = withResult (potentialOutput g a φ X) ∧ F φ X ∧
      ∀ ψ Y, F ψ Y → P.cost X ≤ P.cost Y

/-- Section 6.3. A chain has 2(m−1) elements. Its selected prefix has length
φ(v) − φ₀(v) + m−1. A table reads the three lengths at its terminals via Q.
The anchor equation forces its selected length to be m−1. -/
def ChainLevels (m : ℕ) (φ₀ φ : Fin n → ℤ) :=
  ∀ v, ∃ t : ℕ, t ≤ 2 * (m-1) ∧ φ v = φ₀ v - (↑(m-1) : ℤ) + t

/-- Section 6.3. Supply an ordinary optimum as the center of the chains. A single
integer program implements the application of minimization with tables, including
the restricted ordinary minimizations. All costs and labels come from the graph. -/
def ThreeChainApplication (solve : ICode) (d b C : ℕ) (g : Fin m ≃ G)
    (P : TableGraph G n e k) (a : Fin n) (input : Value) :=
  ∀ φ₀ X, Ordinary P (.inr a) φ₀ X →
    (∀ ψ Y, Ordinary P (.inr a) ψ Y → P.cost X ≤ P.cost Y) →
    let data := Value.pair input (.integerVector ((List.ofFn φ₀).eraseIdx a.val).get)
    Runs solve d b P.dimensions data (PotentialOptimum g P a (ChainLevels m φ₀)) C

/-- Theorem 6.1 (Optimization over potentials).
For fixed G and explicit tables satisfying Definition 4.1, solve (3.1)–(3.2). Return optimal
integral potentials, traces and labels, or report infeasibility, in deterministic strongly
polynomial time. Both the full algorithm and its three-chain subroutine work uniformly
over numbered groups with degrees computable from the order and a common coefficient per G. -/
theorem optimizationOverPotentials :
    ∃ (p chains : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      let d := time (Fintype.card G)
      let b := bits (Fintype.card G)
      ∀ {n e k : ℕ} (g : Fin (Fintype.card G) ≃ G)
        (P : TableGraph G n e k) (anchor : Fin n), P.Valid → P.D.Connected →
        let input := Value.pair (P.input g) (.idx anchor.val)
        ThreeChainApplication chains d b C g P anchor input ∧
        Runs p d b P.dimensions input (PotentialOptimum g P anchor (fun _ ↦ True)) C := by
  sorry

end GroupConstrainedIP

end GroupOptimization
