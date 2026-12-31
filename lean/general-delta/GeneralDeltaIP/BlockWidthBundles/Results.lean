import GeneralDeltaChallenges.BlockWidthLift
import GeneralDeltaIP.Binary.CutOrder

/-! # Layouts of small sets and unions of bounded fibers -/

namespace GroupOptimization.GeneralDeltaIP.BlockWidth

open Binary Relations
open scoped Classical

/-- Attach fibers one at a time. Every intermediate union has the
prescribed cut bound, and each fiber brings its own layout. -/
private theorem assemble {E C : Type} [Fintype C] (U : Space E) (t : E → C)
    (X : Set C) (k : ℕ) (single : ∀ c ∈ X, Layout U k (t ⁻¹' {c}))
    (cuts : ∀ Y ⊆ X, cutOrder U (t ⁻¹' Y) ≤ k) : Layout U k (t ⁻¹' X) := by
  induction X, Set.toFinite X using Set.Finite.induction_on with
  | empty => exact .leaf (by simp) (cuts _ Set.Subset.rfl)
  | @insert c X fresh _ ih =>
    have sub := Set.subset_insert c X
    have left := single c (Set.mem_insert c X)
    have right := ih (fun i hi ↦ single i (sub hi)) (fun Y h ↦ cuts Y (h.trans sub))
    have top := cuts _ Set.Subset.rfl
    rw [← Set.singleton_union,Set.preimage_union] at top ⊢
    apply Layout.fork _ left right top
    exact Set.disjoint_left.mpr fun i hi hx ↦ fresh ((show t i = c from hi) ▸
      (show t i ∈ X from hx))

theorem small : Small := by
  intro E _ U S b size
  have cuts (Y : Set E) (sub : Y ⊆ S) : cutOrder U Y ≤ b := by
    apply (cutOrder_le_card U Y).trans
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard sub).trans size
  exact assemble U id S b (fun i hi ↦
    .leaf (by simp) (cuts _ (Set.singleton_subset_iff.mpr hi))) cuts

theorem bundles : Bundles := by
  intro E C _ _ U t X b w bound cuts
  exact assemble U t X (b+w)
    (fun c _ ↦ small U _ _ ((bound c).trans (Nat.le_add_right _ _)))
    (fun Y sub ↦ (cuts Y sub).trans (Nat.le_add_left _ _))

end GroupOptimization.GeneralDeltaIP.BlockWidth
