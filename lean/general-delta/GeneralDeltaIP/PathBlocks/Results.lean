import GeneralDeltaChallenges.PathBlocks

/-! # Connected blocks of internal path supports -/

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
    {u v : Fin r}

theorem mem_block : v ∈ block D P u ↔ Stable.CanReach (adjacency D P) u v := by
  simp [block]

theorem mem_adjacency : (u,v) ∈ adjacency D P ↔
    ∃ j ∈ P.inner, D u j ≠ 0 ∧ D v j ≠ 0 := by
  simp [adjacency]

theorem block_const {α : Sort*} {f : Fin r → α}
    (step : ∀ i j, (i,j) ∈ adjacency D P → f i = f j) (h : v ∈ block D P u) :
    f u = f v := by
  rw [mem_block] at h
  induction h with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (step _ _ edge)

private theorem edge_subset (edge : (u,v) ∈ adjacency D P) : block D P v ⊆ block D P u := by
  intro x hx
  exact mem_block.mpr (Relation.ReflTransGen.head edge (mem_block.mp hx))

private theorem edge_eq (edge : (u,v) ∈ adjacency D P) : block D P u = block D P v := by
  obtain ⟨j,hj,a,b⟩ := mem_adjacency.mp edge
  exact Subset.antisymm (edge_subset (mem_adjacency.mpr ⟨j,hj,b,a⟩)) (edge_subset edge)

theorem partition : Partition := by
  intro r n k p D P
  have self (i) : i ∈ block D P i := mem_block.mpr .refl
  have same (i j) : j ∈ block D P i ↔ block D P i = block D P j :=
    ⟨block_const (fun _ _ h ↦ edge_eq h),fun h ↦ h.symm ▸ self j⟩
  have member (i) : block D P i ∈ blocks D P := mem_image_of_mem _ (mem_univ i)
  refine ⟨self,same,?_,?_,?_,?_⟩
  · intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact ⟨i,self i⟩
  · intro A hA B hB ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact disjoint_left.mpr fun x hi hj ↦ ne (((same i x).mp hi).trans ((same j x).mp hj).symm)
  · exact eq_univ_of_forall fun i ↦ mem_biUnion.mpr ⟨_,member i,self i⟩
  intro j hj
  by_cases zero : D.col j = 0
  · exact Or.inl zero
  obtain ⟨i,hi⟩ := Function.ne_iff.mp zero
  refine Or.inr ⟨_,member i,?_⟩
  intro x off
  by_contra nz
  exact off (mem_block.mpr (.single (mem_adjacency.mpr ⟨j,hj,hi,nz⟩)))

theorem contained : Contained := by
  intro r n k p D P X a c f draw A hA
  obtain ⟨i,_,rfl⟩ := mem_image.mp hA
  have step (u v) (edge : (u,v) ∈ adjacency D P) : f u = f v := by
    obtain ⟨j,hj,hu,hv⟩ := mem_adjacency.mp edge
    obtain ⟨e,support⟩ := (draw.inner j hj).2
    have same (x) (h : D x j ≠ 0) : f x = e :=
      (mem_filter.mp (show x ∈ Part f e from by_contra fun off ↦ h (support x off))).2
    exact (same u hu).trans (same v hv).symm
  exact ⟨f i,fun x hx ↦ mem_filter.mpr ⟨mem_univ _,(block_const step hx).symm⟩⟩

end GroupOptimization.GeneralDeltaIP.PathPlacement
