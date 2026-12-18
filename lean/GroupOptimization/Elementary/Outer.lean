module

public import GroupOptimization.Elementary.Linked
public import GroupOptimization.Statements.OuterReturns
import all GroupOptimization.EP.OuterThirdsFence

/-!
# Routing through outer thirds

Use OuterReturns's final subfence construction with the explicit LinkedFence value.
Every use of linkedness remains in the ambient union of the paths.
-/

namespace GroupOptimization.OuterReturns

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure GroupOptimization.OrderedReturns

universe u

public theorem explicit :
  ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, m = 12 * Elementary.linkSize k ∧ 1 ≤ m ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V)
      (p c r : ℕ), m ≤ p → m ≤ r →
      ∀ (F : AlternatingFence D (6 * p) c) (R : Linkage D r), OuterThirdReturns F R →
        HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k) := by
  intro k hk
  obtain ⟨_,_,_,_,_,q,eq,_,_,hq,close⟩ := LinkedFence.explicit.{u} k hk
  let m := 12*q
  refine ⟨m,by rw [← eq],by dsimp [m]; omega,?_⟩
  intro V _ _ D p c r hp hr F R ends
  let G := unionGraph F R
  let FG := LinkedFence.fenceOn (G := G) F le_sup_left
  let RG := LinkedFence.castLink (G := G) R le_sup_right
  have hRG : OuterThirdReturns FG RG := ends
  obtain ⟨E,ports,sub⟩ := subfence FG hq (m := m) rfl hp (hr.trans (width F R ends))
  have card := Finset.card_union_le E.cols.starts E.cols.ends
  rw [Linkage.card_starts,Linkage.card_ends] at card
  have wl := linked FG RG hRG ports (by dsimp [m]; omega) hr
  obtain ⟨Q,full,minor,_⟩ := close V G E wl
  exact in_original_union F R E Q sub full minor

end GroupOptimization.OuterReturns
