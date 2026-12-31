import GeneralDeltaChallenges.WallGraphZone

/-! # A linked edge set cannot pass through two disjoint zones -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Relations
open scoped Classical

private theorem boundary_hit {M V : Type} {a b : M → V} {X B : Set M} {D A P : Set V}
    (zone : Zone a b X D A P) (link : Linked a b B D)
    {u v : V} (hu : u ∈ vertices a b B) (inside : u ∈ A)
    (hv : v ∈ vertices a b B) (away : v ∉ D) (outside : v ∉ A) :
    ∃ w ∈ vertices a b X ∩ vertices a b B, w ∈ A := by
  by_contra! miss
  have off (w : V) (hw : w ∈ vertices a b B) : w ∉ P :=
    fun h ↦ miss w ⟨zone.onDisk h,hw⟩ (zone.boundary h)
  let f : Bits V := A.indicator (fun _ ↦ 1)
  have step (e : M) (he : e ∈ B) (left : a e ∉ D) (right : b e ∉ D) :
      f (a e) = f (b e) := by
    have same : a e ∈ A ↔ b e ∈ A := by
      constructor
      · intro ha
        exact (zone.exit e (.inl ⟨ha,off _ (.inl ⟨e,he,rfl⟩)⟩)).2.resolve_right right
      intro hb
      exact (zone.exit e (.inr ⟨hb,off _ (.inr ⟨e,he,rfl⟩)⟩)).1.resolve_right left
    by_cases ha : a e ∈ A
    · simp [f,ha,same.mp ha]
    simp [f,ha,mt same.mpr ha]
  have eq := link f step u hu (Set.disjoint_left.mp zone.clear inside) v hv away
  simp [f,inside,outside] at eq

theorem miss : Miss := by
  intro M V a b X B D A P zones dis link joint
  by_cases left : Disjoint (A 0) (vertices a b B)
  · exact ⟨0,left⟩
  by_cases right : Disjoint (A 1) (vertices a b B)
  · exact ⟨1,right⟩
  obtain ⟨u,hu,ub⟩ := Set.not_disjoint_iff.mp left
  obtain ⟨v,hv,vb⟩ := Set.not_disjoint_iff.mp right
  obtain ⟨p,hp,pa⟩ := boundary_hit (zones 0) link ub hu vb
    (Set.disjoint_left.mp (zones 1).clear hv) (Set.disjoint_right.mp dis hv)
  obtain ⟨q,hq,qa⟩ := boundary_hit (zones 1) link vb hv ub
    (Set.disjoint_left.mp (zones 0).clear hu) (Set.disjoint_left.mp dis hu)
  exact (Set.disjoint_left.mp dis pa (joint hq hp ▸ qa)).elim

end GroupOptimization.GeneralDeltaIP.WallGraph
