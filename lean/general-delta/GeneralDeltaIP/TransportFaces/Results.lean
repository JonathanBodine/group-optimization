import GeneralDeltaChallenges.TransportSphere

/-! # Gradients on the two sides of the annulus -/

namespace GroupOptimization.GeneralDeltaIP.Transport

open Relations PairRepair Clique WallGraph
open scoped Classical

variable {F M N J : Type}

/-- The potentials at the two cap vertices contribute independently of
the ordinary face potentials. -/
private theorem face_gradient (c d : F → J) (q : M ⊕ N → J) (v : Bits (J ⊕ Bool)) :
    cuts (faces c q) (caps M N d) v =
      edgeRead c d q Set.univ (v ∘ Sum.inl) +
        (v (.inr false) • cap F M N 1 0 + v (.inr true) • cap F M N 0 1) := by
  funext i
  rcases i with i|(i|i) <;> simp [cuts,faces,caps,edgeRead,cap]

theorem faceGraph : FaceGraph := by
  intro F M N J c d q
  let a := cap F M N 1 0
  let b := cap F M N 0 1
  let L := cuts (faces c q) (caps M N d)
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [face_gradient]
    refine Submodule.mem_sup.mpr ⟨_,⟨v ∘ Sum.inl,rfl⟩,_,?_,rfl⟩
    let S := Submodule.span (ZMod 2) {a,b}
    exact S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp [a])))
      (S.smul_mem _ (Submodule.subset_span (by simp [b])))
  apply sup_le
  · rintro _ ⟨u,rfl⟩
    refine ⟨Sum.elim u 0,?_⟩
    rw [face_gradient]
    simp
  apply Submodule.span_le.mpr
  have basis (v : Bits Bool) : L (Sum.elim 0 v) = v false • a + v true • b := by
    unfold L
    rw [face_gradient]
    change edgeRead c d q Set.univ 0 + (v false • a + v true • b) = _
    rw [map_zero,zero_add]
  rintro _ (rfl|h)
  · refine ⟨Sum.elim 0 (fun i ↦ if i then 0 else 1),?_⟩
    change L _ = a
    rw [basis]
    simp
  rw [Set.mem_singleton_iff] at h
  rw [h]
  refine ⟨Sum.elim 0 (fun i ↦ if i then 1 else 0),?_⟩
  change L _ = b
  rw [basis]
  simp

/-- Along a boundary edge the gradient is the difference of adjacent
terminal values, while the physical edge readings are unchanged. -/
theorem rimGraph : RimGraph := by
  intro F M N I a b p s t
  let B := boundaryMap F (both (cuts id s) (cuts id t))
  have eq (u : Bits I) :
      cuts (starts a p) (ends b p s t) u = B (edgeRead a b p Set.univ u) := by
    funext i
    rcases i with i|(i|i)
    · change u (a i) + u (b i) = edgeRead a b p Set.univ u (.inl i)
      simp [edgeRead]
    · rfl
    · rfl
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨u,rfl⟩,(eq u).symm⟩
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  exact ⟨u,eq u⟩

end GroupOptimization.GeneralDeltaIP.Transport
