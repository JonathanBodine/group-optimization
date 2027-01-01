import GeneralDeltaIP.AstraDisk.Stars

/-! # Replacing all the stars by polygonal boundaries -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {I F V E : Type} {a : I → F} {x : I → Plane} {c : F → Plane}
    {J : I → Set Plane} {W : Set Plane} {D : F → Set Sphere}

lemma Stars.replace [Finite I] (h : Stars a x c J W) (f : F) (A : Set Plane) (poly : PolySet A)
    (sub : W ⊆ A) (clean : hub a c J f ∩ A ⊆ W) :
    ∃ U, PDomain U ∧ lip U ∩ W = leaves a x f ∧ lip U ∩ A ⊆ W := by
  have off : c f ∉ A := fun m ↦ h.off _ (clean ⟨.inl rfl,m⟩)
  let B := {i // a i = f}
  have arm : ∀ i : B, PolySet (J i) ∧ Arm (c f) (x i) (J i) ∧ J i ∩ A = {x i.val} := by
    rintro ⟨i,rfl⟩
    obtain ⟨p,b,eq⟩ := h.arm i
    refine ⟨p,b,Subset.antisymm ?_ (eq.ge.trans (inter_subset_inter_right _ sub))⟩
    rintro z ⟨m,n⟩
    exact eq.le ⟨m,clean ⟨hub.mem i m,n⟩⟩
  have pair : ∀ i j : B, i ≠ j → J i ∩ J j ⊆ {c f} := by
    intro i j ne
    have e := h.distinct i j (fun e ↦ ne (Subtype.ext e)) (i.property.trans j.property.symm)
    rwa [i.property] at e
  obtain ⟨U,d,eq⟩ := starDisk (c f) A poly off (fun i : B ↦ x i) (fun i ↦ J i) arm pair
  have incl := eq.le.trans (h.nodes f)
  exact ⟨U,d,Subset.antisymm ((inter_subset_inter_right _ sub).trans eq.le)
    (subset_inter (eq.ge.trans inter_subset_left) (h.nodes f)),incl⟩

structure Boxes (a : I → F) (x : I → Plane) (c : F → Plane) (J : I → Set Plane)
    (W : Set Plane) (S : Set F) (D : F → Set Sphere) : Prop where
  domain : ∀ f ∈ S, PDomain (D f)
  contacts : ∀ f ∈ S, lip (D f) ∩ W = leaves a x f
  apart : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → lip (D f) ∩ lip (D g) ⊆ W
  pending : ∀ f ∈ S, ∀ g ∉ S, lip (D f) ∩ hub a c J g ⊆ W

lemma Stars.boxes [Finite I] [Finite F] (h : Stars a x c J W) (S : Set F) :
    ∃ D, Boxes a x c J W S D := by
  have finite : S.Finite := finite_univ.subset (subset_univ _)
  induction S,finite using Set.Finite.induction_on with
  | empty => exact ⟨fun _ ↦ ∅,by constructor <;> simp⟩
  | @insert f S fresh fin ih =>
    obtain ⟨D,b⟩ := ih
    let T := {g | g ∉ insert f S}
    let A := W ∪ (⋃ g ∈ S, lip (D g)) ∪ ⋃ g ∈ T, hub a c J g
    have poly : PolySet A :=
      PolySet.union (PolySet.union (PolySet.finite h.finite)
        (PolySet.biUnion fin (fun g m ↦ (b.domain g m).poly)))
        (PolySet.biUnion (finite_univ.subset (subset_univ T)) (fun g _ ↦ h.poly g))
    have clean : hub a c J f ∩ A ⊆ W := by
      rintro z ⟨hz,(m|m)|m⟩
      · exact m
      · obtain ⟨g,hg,k⟩ := mem_iUnion₂.mp m
        exact b.pending g hg f fresh ⟨k,hz⟩
      obtain ⟨g,hg,k⟩ := mem_iUnion₂.mp m
      exact h.separate f g (fun e ↦ hg (.inl e.symm)) ⟨hz,k⟩
    obtain ⟨U,d,eq,off⟩ := h.replace f A poly
      (subset_union_left.trans subset_union_left) clean
    let Z := Function.update D f U
    have same : ∀ g ∈ S, Z g = D g := fun g m ↦
      Function.update_of_ne (show g ≠ f from fun e ↦ fresh (e ▸ m)) _ _
    have new : Z f = U := Function.update_self ..
    refine ⟨Z,?_,?_,?_,?_⟩
    · rintro _ (rfl|m)
      · rwa [new]
      rw [same _ m]; exact b.domain _ m
    · rintro _ (rfl|m)
      · rwa [new]
      rw [same _ m]; exact b.contacts _ m
    · rintro i hi j hj ne
      rcases hi with e|hi <;> rcases hj with e'|hj
      · exact (ne (e.trans e'.symm)).elim
      · rw [e,new,same _ hj]
        exact fun _ m ↦ off ⟨m.1,.inl (.inr (mem_iUnion₂.mpr ⟨_,hj,m.2⟩))⟩
      · rw [e',new,same _ hi]
        exact fun _ m ↦ off ⟨m.2,.inl (.inr (mem_iUnion₂.mpr ⟨_,hi,m.1⟩))⟩
      rw [same _ hi,same _ hj]; exact b.apart _ hi _ hj ne
    rintro i (e|hi) j hj
    · rw [e,new]
      exact fun _ m ↦ off ⟨m.1,.inr (mem_iUnion₂.mpr ⟨_,hj,m.2⟩)⟩
    rw [same _ hi]; exact b.pending _ hi _ (fun m ↦ hj (.inr m))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
