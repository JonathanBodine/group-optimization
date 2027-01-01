import GeneralDeltaChallenges.AstraDiskNodeDraw
import GeneralDeltaIP.AstraDisk.RimGaps

/-! # The stars in a polygonal incidence drawing -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {I F V E : Type} {a : I → F} {x : I → Plane} {c : F → Plane}
    {J : I → Set Plane} {W : Set Plane} {D : F → Set Sphere}

def hub (a : I → F) (c : F → Plane) (J : I → Set Plane) (f : F) :=
  insert (c f) (⋃ i ∈ {i | a i = f}, J i)

def leaves (a : I → F) (x : I → Plane) (f : F) := range fun i : {i // a i = f} ↦ x i.val

structure Stars (a : I → F) (x : I → Plane) (c : F → Plane) (J : I → Set Plane)
    (W : Set Plane) : Prop where
  finite : W.Finite
  off : ∀ f, c f ∉ W
  arm : ∀ i, PolySet (J i) ∧ Arm (c (a i)) (x i) (J i) ∧ J i ∩ W = {x i}
  distinct : ∀ i j, i ≠ j → a i = a j → J i ∩ J j ⊆ {c (a i)}
  separate : ∀ f g, f ≠ g → hub a c J f ∩ hub a c J g ⊆ W

lemma hub.mem (i : I) : J i ⊆ hub a c J (a i) :=
  fun _ m ↦ .inr (mem_iUnion₂.mpr ⟨i,rfl,m⟩)

lemma Stars.poly [Finite I] (h : Stars a x c J W) (f : F) : PolySet (hub a c J f) := by
  rw [hub,← singleton_union]
  exact PolySet.union (PolySet.finite (finite_singleton _))
    (PolySet.biUnion (finite_univ.subset (subset_univ _)) (fun i _ ↦ (h.arm i).1))

lemma Stars.nodes (h : Stars a x c J W) (f : F) : leaves a x f ⊆ W := by
  rintro _ ⟨i,rfl⟩
  exact ((h.arm i.val).2.2.ge rfl).2

lemma PlaneDrawing.arcs {b b' : I → V} {p : V → Plane} {γ : I → ℝ → Plane}
    (d : PlaneDrawing b b' p γ) (i : I) : Arm (p (b i)) (p (b' i)) (trace γ i) := by
  obtain ⟨h,inj,ends⟩ := d.edges i
  rcases ends with ⟨e,r⟩|⟨e,r⟩
  · exact (show PlaneArc _ _ _ from ⟨_,h,inj,e,r,rfl⟩).lift
  exact (show PlaneArc _ _ _ from ⟨_,h,inj,e,r,rfl⟩).lift.reverse

lemma PlaneDrawing.stars [Finite V] {b : I → V} {p : F ⊕ V → Plane} {γ : I → ℝ → Plane}
    (inj : Injective (fun i ↦ (a i,b i))) (d : PlaneDrawing (Sum.inl ∘ a) (Sum.inr ∘ b) p γ)
    (poly : ∀ i, Polygonal (trace γ i)) :
    Stars a (p ∘ Sum.inr ∘ b) (p ∘ Sum.inl) (trace γ) (range (p ∘ Sum.inr)) := by
  have off : ∀ f, p (.inl f) ∉ range (p ∘ Sum.inr) := by
    rintro f ⟨v,e⟩
    have := d.vertices e
    contradiction
  have center : ∀ f i, p (.inl f) ∈ trace γ i → f = a i := by
    intro f i hi
    simpa using d.through i (.inl f) hi
  have node : ∀ v i, p (.inr v) ∈ trace γ i → v = b i := by
    intro v i hi
    simpa using d.through i (.inr v) hi
  refine ⟨finite_range _,off,?_,?_,?_⟩
  · intro i
    have arm := d.arcs i
    refine ⟨PTrace.polygonal (poly i),arm,Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨Arm.right arm,mem_range_self _⟩)⟩
    rintro _ ⟨hi,v,rfl⟩
    exact congrArg (p ∘ Sum.inr) (node v i hi)
  · intro i j ne eq z hit
    obtain ⟨f|v,rfl⟩ := d.meet i j ne hit
    · exact congrArg (p ∘ Sum.inl) (center f i hit.1)
    exact (ne (inj (Prod.ext eq ((node v i hit.1).symm.trans (node v j hit.2))))).elim
  intro f g ne z hit
  rcases hit with ⟨e|m,e'|m'⟩
  · exact (ne (Sum.inl.inj (d.vertices (e.symm.trans e')))).elim
  · obtain ⟨j,hj,k⟩ := mem_iUnion₂.mp m'
    subst z
    exact (ne ((center f j k).trans hj)).elim
  · obtain ⟨i,hi,k⟩ := mem_iUnion₂.mp m
    subst z
    exact (ne.symm ((center g i k).trans hi)).elim
  obtain ⟨i,hi,k⟩ := mem_iUnion₂.mp m
  obtain ⟨j,hj,l⟩ := mem_iUnion₂.mp m'
  change a i = f at hi
  change a j = g at hj
  have ij : i ≠ j := fun e ↦ ne (hi.symm.trans ((congrArg a e).trans hj))
  obtain ⟨w|v,rfl⟩ := d.meet i j ij ⟨k,l⟩
  · exact (ne (((center w i k).trans hi).symm.trans ((center w j l).trans hj))).elim
  exact ⟨v,rfl⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
