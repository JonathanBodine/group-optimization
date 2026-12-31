import GeneralDeltaIP.TreeGates.Side

/-!
# A centre with quiet incident sides

When one side at every cut is quiet, choose a deepest vertex whose
incoming complement is quiet. The same conclusion holds if the root
is the only possible choice.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N n e b l : ℕ} {D : Arena N n e} (L : Layout D b l)

namespace Layout

def gate (j : Fin l) : D.Gate where
  L := L.side (L.S.tree.branch j) j
  R := L.side (L.S.tree.branch j)ᶜ j
  σ := L.trace j
  apart := L.sides_disjoint _ _
  left := fun i ↦ by simp [trace]
  right := fun i ↦ by simp [trace]
  balance := L.balanced j
  split := by
    intro u hu hz
    let U := L.S.tree.branch j
    have same (h) (ne : j ≠ h) :
        L.S.tree.parent h ∈ Uᶜ ↔ L.S.tree.child h ∈ Uᶜ := by
      simp [U, L.S.tree.cut j h ne]
    exact ⟨_, _, L.mask_ker U j (L.S.tree.cut j) hu hz, L.mask_ker Uᶜ j same hu hz,
      L.mask_on U j u, L.mask_on Uᶜ j u, L.mask_sum U j hz⟩

theorem sink (R) (one : D.Single (Set.range L.gate) R) : ∃ u, L.Sink R u := by
  let good (v : Fin b) := ∀ j, L.S.tree.child j = v → D.Quiet (R ∩ (L.gate j).R)
  let choices := univ.filter good
  have init : L.S.tree.root ∈ choices := mem_filter.mpr
    ⟨mem_univ _, fun j e ↦ (L.S.tree.not_root j e).elim⟩
  obtain ⟨u, hu, best⟩ := choices.exists_min_image (fun v ↦ (L.S.tree.down v).card)
    ⟨_, init⟩
  refine ⟨u, ?_⟩
  intro j hj
  rcases hj with hp|hc
  · have ne : L.S.tree.child j ≠ u := hp ▸ L.S.tree.distinct j
    rw [wing, ite_eq_right ne]
    apply (one _ (Set.mem_range_self j)).resolve_right
    intro right
    have hg : good (L.S.tree.child j) := by
      intro i e
      rw [L.S.tree.injective e]
      exact right
    have le := best _ (mem_filter.mpr ⟨mem_univ _, hg⟩)
    rw [← hp] at le
    exact (L.S.tree.smaller j).not_ge le
  · rw [wing, ite_eq_left hc]
    exact (mem_filter.mp hu).2 j hc

end Layout

theorem treeGates : TreeGates :=
  fun _ L ↦ ⟨L.gate, fun _ ↦ ⟨rfl,rfl,rfl⟩, L.sink⟩

theorem quiet_of_localization (loc : Localization) : QuietReduction := by
  intro one d C k q p hd hp
  obtain ⟨b, hb⟩ := one d C k (0 + 3*k) q p hd hp
  obtain ⟨a, ha⟩ := loc d C k 0 b hd
  refine ⟨a, ?_⟩
  intro G _ _ size coprime N n e b l D L label prime rule center cap
  obtain ⟨cuts, _, sink⟩ := treeGates D L
  refine ha D (Set.range cuts) center ?_ univ ∅ ?_ (by simp) cap
  · intro R B hs bound lim single
    obtain ⟨u, hu⟩ := sink R single
    exact hb size coprime D L label prime rule center R B hs bound lim u hu
  · exact ⟨by simp, fun _ _ _ ↦ Or.inl (fun _ h ↦ (h (mem_univ _)).elim)⟩

end GroupOptimization.GeneralDeltaIP.Packing
