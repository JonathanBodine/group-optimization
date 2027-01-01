import GeneralDeltaIP.AstraDisk.Allow

/-! # A connected polygonal set admits chains between all its points -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma PolySet.into (poly : PolySet A) (con : IsPreconnected A) (hx : x ∈ A) (hy : y ∈ A) :
    Into A x y := by
  obtain ⟨S,hs,rfl⟩ := poly.pieces
  let f := fun e : Plane × Plane ↦ seg e.1 e.2
  let good := fun e ↦ ∃ z ∈ f e, Into (carrier S) x z
  let P := ⋃ e ∈ {e ∈ S | good e}, f e
  let Q := ⋃ e ∈ {e ∈ S | ¬ good e}, f e
  have cl : ∀ T ⊆ S, IsClosed (⋃ e ∈ T, f e) :=
    fun _ sub ↦ (hs.subset sub).isClosed_biUnion fun _ _ ↦
      (Schoenflies.isCompact_segment ..).isClosed
  have cover : carrier S ⊆ P ∪ Q := by
    intro z hz
    obtain ⟨e,he,h⟩ := mem_iUnion₂.mp hz
    by_cases g : good e
    · exact .inl (mem_iUnion₂.mpr ⟨e,⟨he,g⟩,h⟩)
    exact .inr (mem_iUnion₂.mpr ⟨e,⟨he,g⟩,h⟩)
  have all : ∀ z ∈ P, Into (carrier S) x z := by
    intro z hz
    obtain ⟨e,⟨he,w,hw,into⟩,h⟩ := mem_iUnion₂.mp hz
    obtain ⟨T,sub,B,path⟩ := into
    have add : seg w z ⊆ carrier S := ((convex_segment _ _).segment_subset hw h).trans
      (subset_iUnion₂_of_subset _ he Subset.rfl)
    exact ⟨_,union_subset sub add,_,path.step (z := z) (by simp)⟩
  have no : ∀ z ∈ Q, ¬ Into (carrier S) x z := by
    intro z hz h
    obtain ⟨e,⟨_,neg⟩,h'⟩ := mem_iUnion₂.mp hz
    exact neg ⟨z,h',h⟩
  have start : Into (carrier S) x x := ⟨_,singleton_subset_iff.mpr hx,_,Chain.start⟩
  have xp := (cover hx).resolve_right (fun h ↦ no _ h start)
  rcases cover hy with m|m
  · exact all _ m
  obtain ⟨z,_,p,q⟩ := isPreconnected_closed_iff.mp con P Q (cl _ (fun _ h ↦ h.1))
    (cl _ (fun _ h ↦ h.1)) cover ⟨x,hx,xp⟩ ⟨y,hy,m⟩
  exact (no _ q (all _ p)).elim

lemma Arm.asChain (a : Arm x y A) (p : PolySet A) : ∃ B, Chain true x y A B := by
  have c := a.connected.preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap (image_subset_range _ _)
  rw [preimage_image_eq _ OnePoint.coe_injective] at c
  obtain ⟨T,sub,B,path⟩ := p.into c.2 (Arm.left a) (Arm.right a)
  obtain ⟨D,ds,F,_,s⟩ := simplifyPaths _ _ _ _ path (Arm.ne a)
  have eq : D = A := OnePoint.coe_injective.image_injective
    (s.2.1.lift.eq_of_subset a (image_mono (ds.trans sub)))
  subst D
  exact ⟨F,s.1⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
