import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.SwitchesOnInducedPathsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.39 (Switches on induced paths). The switches of an outside column or
row have diameter at most one in the site or tie numbering, so there are at most two
and they are consecutive. A singleton column switch forces both incident ties on
every outside row meeting that column. -/
theorem switchesOnInducedPaths {R C S T : Type} [Fintype S] [Fintype T]
    (P : Data R C S T) (hP : Admissible P) (L : InducedPath P) :
    (∀ b ∉ Set.range L.tie, ∀ i j, P.jump (L.site i) b = 1 → P.jump (L.site j) b = 1 →
      |i - j| ≤ 1) ∧
    (∀ r ∉ Set.range L.site, ∀ i j, P.jump r (L.tie i) = 1 → P.jump r (L.tie j) = 1 →
      |i - j| ≤ 1) ∧
    ∀ b ∉ Set.range L.tie, ∀ j, (∀ i, P.jump (L.site i) b = 1 ↔ i = j) →
      ∀ r ∉ Set.range L.site, P.jump r b = 1 →
        P.jump r (L.tie (j - 1)) = 1 ∧ P.jump r (L.tie j) = 1 := by
  have tests := switchesOnInducedPaths_aux_local P hP
  have rev := Shared.Alignment.reverseLine (asTimed P) L.site L.tie L.induced
  exact ⟨fun b _ ↦ tests.bound L.site L.tie L.induced b,
    fun r _ ↦ tests.across _ _ rev r,
    fun b _ j alone r _ ↦ tests.test L.site L.tie L.induced b j alone r⟩

end GroupOptimization.DeltaModularIP
end
