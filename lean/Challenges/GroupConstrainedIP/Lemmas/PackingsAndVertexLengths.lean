import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.PackingData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs NetworkOpt

/-- Lemma 8.2 (Rounding a list of cycles of bounded cost). For quotient-labelled cycles
of mass at least Ξ₂, return an arc set of cost at most Ξ₁a. After every deletion of at
most κ vertices it still contains a cycle of nonzero quotient gain. -/
theorem roundingCycles :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m κ : ℕ, 2 ≤ m → Wall.PackingGainsAfterDeletion.{0,0,0} m κ →
      let d := time (m,κ)
      let b := bits (m,κ)
      ∀ (Γ : Type) [AddCommGroup Γ] {n e k : ℕ} (g : Fin k ≃ Γ)
        (P : PricedGraph Γ n e) (a : Fractions 1) (U : CycleList P.D), k ≤ m →
        0 ≤ P.price.val → 0 < a.val 0 → Light P ⊥ (a.val 0) (Ξ₂ m κ) U →
        let input := Value.pair (.pricedGraph g P) (.pair (.fractions a) (cyclesInput U))
        Runs q d b (n+e+U.count) (packingInput m κ input) fun out ↦
          ∃ S : Finset (Fin e), out = .mask S ∧ (∑ j ∈ S, P.price.val j) ≤ Ξ₁ m κ * a.val 0 ∧
          ∀ X : Finset (Fin n), X.card ≤ κ →
            ∃ C : SimpleCycle P.D, C.gain ≠ 0 ∧ Disjoint C.verts X ∧ ∀ i ∈ C.arcs, i ∈ S := by
  sorry

/-- Claim 8.A (Test for a fixed subgroup). Under the hypotheses of Theorem 8.1 fix a maximal
proper subgroup containing H. Test this subgroup alone, returning either valid lengths
or the mass list for Γ = G/L. -/
theorem testForFixedSubgroup :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m κ : ℕ, 2 ≤ m → Wall.PackingGainsAfterDeletion.{0,0,0} m κ →
      let d := time (m,κ)
      let b := bits (m,κ)
      ∀ (G : Type) [AddCommGroup G] {n e k : ℕ} (g : Fin k ≃ G)
        (P : PricedGraph G n e) (a : Fractions 1) (H L : AddSubgroup G), k ≤ m →
        H ≤ L → IsCoatom L → 0 ≤ P.price.val → 0 < a.val 0 →
        let input := Value.pair (.pricedGraph g P) (.pair (.fractions a)
          (.pair (subgroupInput g H) (subgroupInput g L)))
        Runs q d b (n+e+k) (packingInput m κ input) fun out ↦
          (∃ y : Fractions n, out = .pair (.bit true) (.fractions y) ∧
            Charges P (a.val 0) L (Ξ₂ m κ) y.val) ∨
          ∃ U : CycleList P.D, out = .pair (.bit false) (cyclesInput U) ∧
            Light P L (a.val 0) (Ξ₂ m κ) U := by
  sorry

end GroupOptimization.GroupConstrainedIP
