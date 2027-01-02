import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Equation (B.8), a maximal family in stage one of Theorem 6.10(1).
Among the bad blocks choose an inclusion-maximal family satisfying the
minority inequality on every small union. -/
theorem minorityFamily [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (b : ℕ) (bad : Finset C) (_blocks : ∀ c, conn V (block p c) ≤ 2 ∧ Small V (block p c))
    (_bad : ∀ c, c ∈ bad ↔ conn V (block p c) = 2 ∧ ¬ GoodTwo V (block p c)) :
    ∃ 𝓕 ⊆ bad, Minority V p b 𝓕 ∧
      ∀ 𝓖 ⊆ bad, 𝓕 ⊆ 𝓖 → Minority V p b 𝓖 → 𝓖 = 𝓕 := by
  obtain ⟨𝓕, _, ⟨sub, good⟩, maximal⟩ := Shared.Wing.Concentration.extend
    (fun S ↦ S ⊆ bad ∧ Minority V p b S) (S := ∅)
    ⟨Finset.empty_subset _, fun _ _ _ _ ↦ by simp [blockCount]⟩
  exact ⟨𝓕, sub, good, fun 𝓖 inc le h ↦ maximal 𝓖 le ⟨inc, h⟩⟩

end GroupOptimization.DeltaModularIP.Reduction
end
