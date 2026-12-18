import Challenges.GroupConstrainedIP.Lemmas.PackingData
import Mathlib.Computability.Partrec
import GroupOptimization.GroupConstrainedIP.SubgroupTransversal

/-!
# Theorem 1.3. Confining packing gains to a subgroup
-/



noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

universe u v w

/-- Theorem 1.3 (Confining packing gains to a subgroup).
For 2 ≤ |G| ≤ m, if Σ(D) omits a gain, deleting at most κ(m) vertices leaves exactly a proper
subgroup as the packing gains. The bound is computable and elementary. -/
theorem confiningPackingGains :
    -- A fixed-height tower can itself serve as κ. Increasing the allowed number
    -- of deletions preserves the same witnesses X and L.
    ∃ κ : ℕ → ℕ, Computable κ ∧ (∃ h, ∀ m, κ m ≤ Elementary.tower h m) ∧
      ∀ m, 2 ≤ m → Wall.PackingGainsAfterDeletion.{u,v,w} m (κ m) := by
  obtain ⟨h, hc, hb⟩ := subgroupTransversalConstruction.{u,v,w}
  exact ⟨Elementary.tower h, hc.to_comp, ⟨h, fun _ ↦ le_rfl⟩, fun m _ ↦ hb m⟩

end GroupConstrainedIP

end GroupOptimization
