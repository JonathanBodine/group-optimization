import GeneralDeltaIP.Trace.Basic

/-! # Generating the glued space from private words and trace lifts -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Trace

variable {K X Y Z : Type} [Field K]

/-- Choose one lift of each coordinate vector of the trace. Subtracting
the corresponding linear combination leaves two independent private words. -/
theorem glue_le_of_generators [Fintype Z] [DecidableEq Z]
    {A : Side K X Z} {B : Side K Y Z} {G : Submodule K (X ⊕ Y → K)}
    (ha : ∀ x ∈ A.privateSpace, Sum.elim x (0 : Y → K) ∈ G)
    (hb : ∀ y ∈ B.privateSpace, Sum.elim (0 : X → K) y ∈ G)
    (hz : ∀ i : Z, ∃ u ∈ G, u ∈ glue A B ∧ A.trace (u ∘ Sum.inl) = Pi.single i 1) :
    glue A B ≤ G := by
  choose v hv hv' htrace using hz
  let T := A.trace.comp (Replication.read K (Sum.inl : X → X ⊕ Y))
  have hT (i : Z) : T (v i) = Pi.single i 1 := htrace i
  intro u hu
  let w := ∑ i, T u i • v i
  have hw : w ∈ G := G.sum_mem fun i _ ↦ G.smul_mem _ (hv i)
  have hw' : w ∈ glue A B := (glue A B).sum_mem fun i _ ↦ (glue A B).smul_mem _ (hv' i)
  have he : T w = T u := by
    simp only [w, map_sum, map_smul, hT]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨hx, hy, hxy⟩ := mem_glue.mp ((glue A B).sub_mem hu hw')
  have h0 : T (u - w) = 0 := by rw [map_sub, he, sub_self]
  have hp := ha _ (mem_privateSpace.mpr ⟨hx, h0⟩)
  have hq := hb _ (mem_privateSpace.mpr ⟨hy, hxy.symm.trans h0⟩)
  have hd : u - w ∈ G := by
    have hsplit : u - w = Sum.elim ((u - w) ∘ Sum.inl) (0 : Y → K) +
        Sum.elim (0 : X → K) ((u - w) ∘ Sum.inr) := by
      funext i
      cases i <;> simp
    rw [hsplit]
    exact G.add_mem hp hq
  exact (sub_add_cancel u w) ▸ G.add_mem hd hw

end GroupOptimization.GeneralDeltaIP.Trace
