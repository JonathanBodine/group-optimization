import GeneralDeltaIP.CriticalSpacing.Window
import GeneralDeltaIP.SparseCuts.Results

/-! # Bounding the number of separated critical heights

If a scope changes on two clipped cuts, it includes a vertex above
the first lower threshold and another below the second upper one.
Its bounded height spread then bounds the distance of the centers.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset CutSystem CriticalSpacing

private theorem cross_bound {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
    {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ} {i : I}
    (height : D.Height h L) (left : Changes (D.scope i) (clip h L x X))
    (right : Changes (D.scope i) (clip h L y Y)) : h x - h y ≤ 4*((L : ℝ)+1) := by
  obtain ⟨u, su, _, _, hu, _⟩ := left
  obtain ⟨_, _, v, sv, _, hv⟩ := right
  have nn : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have low : h x - (L + 1 : ℝ) ≤ h u := mem_above.mp (mem_inter.mp hu).2
  have high : h v < h y + (L + 1 : ℝ) := by
    apply lt_of_not_ge
    intro ge
    exact hv (mem_inter.mpr ⟨mem_union_right _ (mem_above.mpr ge), mem_above.mpr (by linarith)⟩)
  linarith [(abs_le.mp (height.2 i u su v sv)).2]

theorem criticalSpacing : CriticalSpacing := by
  intro G V I _ _ _ _ _ q L card D test h height A crit gap
  choose Z ok eff using fun x : A ↦ effective_clip height (crit x.val x.property)
  let X (x : A) := clip h L x.val (Z x)
  have apart : Pairwise (fun x y ↦ D.Apart (X x) (X y)) := by
    intro x y ne i hx hy
    have sep := gap x.val x.property y.val y.property (fun eq ↦ ne (Subtype.ext eq))
    apply sep.not_ge
    rw [abs_le]
    exact ⟨by linarith [cross_bound height hy hx], cross_bound height hx hy⟩
  simpa using sparseCuts card D test X ok eff apart

end GroupOptimization.GeneralDeltaIP.Packing
