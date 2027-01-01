import GeneralDeltaIP.AstraDisk.Chain

/-! # First hits and elimination of self-intersections -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z w : Plane} {A B C D : Set Plane} {S : Set (Plane × Plane)} {O : Set Sphere}

/-- The stub cut by the first hit. The first-hitting-time theorem is from
the vertex square construction in Schoenflies.Graph.VertexSquares. -/
lemma cutStub (h : IsClosed A) (hy : y ∈ A) (z : Plane) :
    ∃ p ∈ A ∩ seg y z, seg p z ⊆ seg y z ∧ A ∩ seg p z = {p} := by
  let γ := fun t : ℝ ↦ z + t • (y - z)
  have cont : Continuous γ := by unfold γ; fun_prop
  have last : γ 1 ∈ A := by simpa [γ] using hy
  obtain ⟨s,hs,_,hp,first⟩ := Schoenflies.exists_first_mem_Icc cont.continuousOn h
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) last
  have on : γ s ∈ seg y z := by
    rw [seg,segment_symm,segment_eq_image']
    exact ⟨s,hs,rfl⟩
  refine ⟨γ s,⟨hp,on⟩,(convex_segment y z).segment_subset on (right_mem_segment ..),
    Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hp,left_mem_segment ..⟩)⟩
  rintro u ⟨hu,hs'⟩
  rw [seg,segment_symm,segment_eq_image'] at hs'
  obtain ⟨t,ht,rfl⟩ := hs'
  have eq : γ (t*s) = z + t • (γ s - z) := by unfold γ; module
  dsimp only at hu ⊢
  rw [← eq] at hu ⊢
  have le := mul_le_of_le_one_left hs.1 ht.2
  rcases le.eq_or_lt with e|lt
  · rw [e]
    exact rfl
  exact (first _ ⟨mul_nonneg ht.1 hs.1,le.trans hs.2⟩ lt hu).elim

lemma Chain.shorten (h : Chain false x y A B) :
    ∃ C ⊆ A, ∃ D ⊆ B, Chain true x y C D := by
  induction h with
  | start => exact ⟨_,Subset.rfl,_,Subset.rfl,.start⟩
  | @step y z A B _ _ ih =>
    obtain ⟨C,sub,D,allowed,path⟩ := ih
    obtain ⟨p,⟨hp,on⟩,stub,meet⟩ := cutStub path.polygonal.isCompact.isClosed path.endpoints.2.1 z
    obtain ⟨F,hf,G,hg,simple⟩ := path.truncate hp
    have bends : G ⊆ insert z (B ∪ A ∩ seg y z) := by
      apply hg.trans
      exact insert_subset (Or.inr (Or.inr ⟨sub hp,on⟩))
        (allowed.trans (subset_union_left.trans (subset_insert _ _)))
    by_cases eq : p = z
    · subst p
      exact ⟨F,(hf.trans sub).trans subset_union_left,G,bends,simple⟩
    have clean : F ∩ seg p z = {p} :=
      Subset.antisymm ((inter_subset_inter hf Subset.rfl).trans meet.subset)
        (singleton_subset_iff.mpr ⟨simple.endpoints.2.1,left_mem_segment ..⟩)
    refine ⟨_,union_subset_union (hf.trans sub) stub,_,?_,simple.step (fun _ ↦ ⟨eq,clean⟩)⟩
    exact insert_subset (Or.inl rfl) (union_subset bends
      (clean.subset.trans (singleton_subset_iff.mpr (bends simple.endpoints.2.2.2.1))))

theorem simplifyPaths : SimplifyPaths := by
  intro x y A B h ne
  obtain ⟨C,hc,D,hd,path⟩ := h.shorten
  exact ⟨C,hc,D,hd,path,PlaneArc.iff.mpr (path.simple.resolve_left fun e ↦ ne e.1),
    polygonal_iff.mpr path.polygonal⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
