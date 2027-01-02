import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.LeastModulusForAffinePricingHelpers.Choice

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)
open leastModulusForAffinePricing_aux_data

/-- Proposition 18.5 (Least modulus for affine pricing). Given the mixture promise at an
unknown M (j₀), find the least successful m (j*), certify it by (18.2) and optimize on X₌.
Every queried modulus j satisfies j ≤ M. The search uses at most |FX| + m optimizations,
m membership tests and Npr^(k₀ + c) arithmetic operations for Npr = n + |FX| + m + k₀ + 2.
Each value uses at most Npr^d words, so every index is strictly below Npr^d. One can enumerate
square systems by storing at most k₀ + 1 row indices and keeping only the best solution so far.
The total charge is at most (Npr^(k₀ + 1) + 2)^d.
Register lengths are polynomial in the input size and log(m + 1), as are index lengths
since |FX| is at most the number of integral points in the input box. The constants c, d and e
are absolute. The program sees neither the counting flag nor the modulus bounds. -/
theorem leastModulusForAffinePricing :
    ∃ (program : Program) (c d e : ℕ), ∀ (k₀ : ℕ) {n : ℕ} (F : Matrix (Fin k₀) (Fin n) ℤ)
      (t : Fin k₀ → ℤ) (p ℓ u : Fin n → ℤ) (X : Set (Fin n → ℤ)) (M : ℕ),
      ℓ ≤ u → X ⊆ Set.Icc ℓ u → 1 ≤ M → ExactMixtures X F t (refinedProfit p ℓ u) M →
      let levels := (F.mulVec '' X).ncard
      let input := start (sliceInput F t p ℓ u)
      ∀ countOptimizations : Bool,
        let call := fun query cost reply ↦
          pricingOracle X F t countOptimizations query cost reply ∧
            ∀ (j : ℕ) (v : Value), query = .pair (.bit true) (.pair (.idx j) v) → j ≤ M
        withOracle call program input fun cost out ↦
          ∃ (m : ℕ) (price answer : Value), out = .pair price answer ∧
            m ≤ M ∧ PriceReply X F t p ℓ u m price ∧ MaxReply (exactSlice X F t) p answer ∧
            cost.calls ≤ (if countOptimizations then levels + m else m) ∧
            let Npr := n + levels + m + k₀ + 2
            (∀ ops, PricingOperations call program input ops out → ops ≤ Npr^(k₀ + c)) ∧
            PricingWordBound call program input (Npr^d) ∧
            cost.time ≤ (Npr^(k₀ + 1) + 2)^d ∧
            cost.bits ≤ (n + k₀ + input.width + m.size + 2)^e := by
  obtain ⟨program,c,d,e,run⟩ := leastModulusForAffinePricing_aux_uniform
  refine ⟨program,c,d,e,?_⟩
  intro k₀ n F t p ℓ u X M order box hM mix levels input count call
  exact run k₀ F t p ℓ u X M order box hM mix count _ (fun _ _ h ↦ h)

end GroupOptimization.DeltaModularIP.StableBox
end
