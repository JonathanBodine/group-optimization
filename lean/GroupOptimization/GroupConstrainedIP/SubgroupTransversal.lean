import GroupOptimization.Wall.Main

/-!
# Construction for Theorem 1.3 (Confining packing gains to a subgroup)
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

universe u v w

/-- Auxiliary construction for Theorem 1.3 (Confining packing gains to a subgroup). See ConfiningPackingGains for the full statement. -/
theorem subgroupTransversalConstruction : ∃ h : ℕ, Primrec (Elementary.tower h) ∧
    ∀ m, Wall.Through.{u,v,w} m (Elementary.tower h m) := by
  obtain ⟨a, _, _, _, _, he, ht⟩ := Wall.main.{u,v,w}
  obtain ⟨h, hb⟩ := he
  refine ⟨h, Elementary.tower_primrec h, ?_⟩
  intro m G _ _ hG hm V E _ _ D hD
  obtain ⟨X, H, hx, hH, hs⟩ := ht m G hG hm V E D hD
  exact ⟨X, H, hx.trans (hb m), hH, hs⟩

end GroupConstrainedIP

end GroupOptimization
