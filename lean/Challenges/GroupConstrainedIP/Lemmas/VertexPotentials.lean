import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.TableData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {n e k : ℕ}

/-- Lemma 6.2 (Bounded change of potentials). From any ordinary optimum, an optimal
potential of the prescribed label, when attainable, is within m − 1 in every coordinate. -/
theorem boundedChangeOfPotentials :
    ∀ (P : TableGraph G n e k) (a : Fin n), GraphProblem P (.inr a) →
      let F := Ordinary P (.inr a)
      ∀ φ₀ X, F φ₀ X → (∀ ψ Y, F ψ Y → P.cost X ≤ P.cost Y) →
        (∃ ψ Y, F ψ Y ∧ totalLabel P Y = P.target) →
        ∃ φ Z, F φ Z ∧ totalLabel P Z = P.target ∧
          (∀ ψ Y, F ψ Y → totalLabel P Y = P.target → P.cost Z ≤ P.cost Y) ∧
          ∀ i, (φ i - φ₀ i).natAbs ≤ Fintype.card G - 1 := by
  sorry

/-- Section 6.2. Arc cost plus independent trace minima. -/
def potentialCost (P : TableGraph G n e k) (φ : Vec ℤ n) :=
  evaluate P.price.val (fun i ↦ φ (P.D.head i) - φ (P.D.tail i)) +
    ∑ j, traceCost (P.table j) (Q P φ j)

/-- Section 6.2. Label h is offered at potential φ with penalty b above the trace minimum. -/
def PenaltyOffer (P : TableGraph G n e k) (j : Fin k) (φ : Vec ℤ n) (h : G) (b : ℚ) :=
  let q := Q P φ j
  (P.table j).offers q h (traceCost (P.table j) q + b)

/-- Lemma 6.3 (Uncrossing with penalties). Domain closure, submodularity and label-preserving
uncrossing with penalty increase at most the submodularity slack. -/
theorem uncrossingWithPenalties :
    ∀ (P : TableGraph G n e k) (a : Fin n), GraphProblem P (.inr a) →
      let D := fun φ ↦ ∃ X, Ordinary P (.inr a) φ X
      let c := potentialCost P
      ∀ φ ψ, D φ → D ψ →
        let lo := φ ⊓ ψ
        let hi := φ ⊔ ψ
        D lo ∧ D hi ∧ c lo + c hi ≤ c φ + c ψ ∧
        ∀ j h h' b b', PenaltyOffer P j φ h b → PenaltyOffer P j ψ h' b' →
          ∃ u v s t, PenaltyOffer P j lo u s ∧ PenaltyOffer P j hi v t ∧
            u + v = h + h' ∧ s + t ≤ b + b' + c φ + c ψ - c lo - c hi := by
  sorry

end GroupOptimization.GroupConstrainedIP
