import GeneralDeltaIP.AstraDisk.Edges
import GeneralDeltaIP.AstraDisk.RemoveArc

/-! # A circle permits at most two radii -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma PlaneArc.lift (h : PlaneArc x y A) : Arc x y (OnePoint.some '' A) := by
  obtain ⟨f,hf,hi,rfl,rfl,rfl⟩ := h
  refine ⟨fun u ↦ OnePoint.some (f u), OnePoint.continuous_coe.comp
    (continuousOn_iff_continuous_domRestrict.mp hf), fun a b eq ↦
    Subtype.ext (hi a.property b.property (OnePoint.coe_injective eq)),rfl,rfl,?_⟩
  ext a
  exact ⟨fun ⟨u,e⟩ ↦ ⟨_,⟨u,u.property,rfl⟩,e⟩,fun ⟨_,⟨u,hu,rfl⟩,e⟩ ↦ ⟨⟨u,hu⟩,e⟩⟩

lemma Arc.fit {a b c : Sphere} {P Q R : Set Sphere} (p : Arc a b P) (q : Arc a b Q)
    (h : P ∩ Q = {a,b}) (r : Arc a c R) (sub : R ⊆ P ∪ Q) (miss : b ∉ R) :
    R ⊆ P ∨ R ⊆ Q := by
  have cover : R \ {a,c} ⊆ P ∪ Q := sdiff_subset.trans sub
  have choice : R \ {a,c} ⊆ P ∨ R \ {a,c} ⊆ Q := by
    by_contra! no
    obtain ⟨u,hu,hup⟩ := Set.not_subset.mp no.1
    obtain ⟨v,hv,hvq⟩ := Set.not_subset.mp no.2
    obtain ⟨w,hw,hw'⟩ := isPreconnected_closed_iff.mp r.remove.1.2 P Q p.closed q.closed
      cover ⟨v,hv,(cover hv).resolve_right hvq⟩ ⟨u,hu,(cover hu).resolve_left hup⟩
    rcases h.le hw' with e|e
    · exact hw.2 (Or.inl e)
    exact miss ((mem_singleton_iff.mp e) ▸ hw.1)
  rw [← r.remove.2]
  exact choice.imp (fun sub ↦ closure_minimal sub p.closed)
    (fun sub ↦ closure_minimal sub q.closed)

lemma Arc.initial {a b c e : Sphere} {P Q R : Set Sphere} (p : Arc a b P) (q : Arc a c Q)
    (r : Arc a e R) (sq : Q ⊆ P) (sr : R ⊆ P) : c ∈ R ∨ e ∈ Q := by
  obtain ⟨f,hf,hi,rfl,rfl,rfl⟩ := p
  have hclosed : IsClosedMap f := fun _ h ↦ (h.isCompact.image hf).isClosed
  obtain ⟨u,rfl⟩ := sq q.right
  obtain ⟨v,rfl⟩ := sr r.right
  rcases le_total u v with le|le
  · exact .inl ((r.connected.preimage_of_isClosedMap hi hclosed sr).2.ordConnected.out
      (show 0 ∈ f ⁻¹' R from r.left) (show v ∈ f ⁻¹' R from r.right)
      (show u ∈ Icc 0 v from ⟨u.property.1,le⟩))
  exact .inr ((q.connected.preimage_of_isClosedMap hi hclosed sq).2.ordConnected.out
      (show 0 ∈ f ⁻¹' Q from q.left) (show u ∈ f ⁻¹' Q from q.right)
      (show v ∈ Icc 0 u from ⟨v.property.1,le⟩))

def ray (x d : Plane) (r : ℝ) := OnePoint.some '' seg x (x + r • d)

lemma ray.arc (hd : ‖d‖ = 1) (hr : 0 < r) : Arc x (x + r • d : Plane) (ray x d r) := by
  apply PlaneArc.lift
  apply PlaneArc.iff.mpr
  apply Schoenflies.isArcBetween_segment
  intro e
  have h := radialPoint hd hr x
  rw [← e,dist_self] at h
  exact hr.ne h

lemma Arc.uniqueRay {a : Sphere} (p : Arc x a U) (hd : ‖d‖ = 1) (hw : ‖w‖ = 1)
    (hr : 0 < r) (sd : ray x d r ⊆ U) (sw : ray x w r ⊆ U) : d = w := by
  by_contra ne
  have hit : ray x d r ∩ ray x w r ⊆ {(x : Sphere)} := by
    rintro _ ⟨⟨y,hy,rfl⟩,h⟩
    have eq : y = x := Schoenflies.radial_inter_radial hd hw ne hr
      ⟨hy,OnePoint.coe_injective.mem_set_image.mp h⟩
    simp [eq]
  have q := ray.arc (x := x) hd hr
  have s := ray.arc (x := x) hw hr
  rcases p.initial q s sd sw with h|h
  · exact q.ne (mem_singleton_iff.mp (hit ⟨q.right,h⟩)).symm
  exact s.ne (mem_singleton_iff.mp (hit ⟨h,s.right⟩)).symm

end GroupOptimization.GeneralDeltaIP.Astra.Disk
