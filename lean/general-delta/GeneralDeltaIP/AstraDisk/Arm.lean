import GeneralDeltaIP.AstraDisk.Draw

/-! # There is one outgoing radius at every polygonal arc endpoint -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

abbrev Arm (x y : Plane) (A : Set Plane) := Arc x y (OnePoint.some '' A)

lemma Arm.left (h : Arm x y A) : x ∈ A := OnePoint.coe_injective.mem_set_image.mp (Arc.left h)

lemma Arm.right (h : Arm x y A) : y ∈ A := OnePoint.coe_injective.mem_set_image.mp (Arc.right h)

lemma Arm.ne (h : Arm x y A) : x ≠ y := fun eq ↦ Arc.ne h (congrArg OnePoint.some eq)

lemma Arm.inside {p : Plane} (_h : Arm x y A) (hp : p ∈ A \ {x,y}) :
    (p : Sphere) ∈ (OnePoint.some '' A) \ {(x : Sphere),(y : Sphere)} := by
  refine ⟨⟨_,hp.1,rfl⟩,?_⟩
  simpa using hp.2

lemma Arm.openTrace (h : Arm x y A) : IsConnected (A \ {x,y}) := by
  have c := h.remove.1
  have eq : OnePoint.some '' (A \ {x,y}) = (OnePoint.some '' A) \ {(x : Sphere),(y : Sphere)} := by
    rw [image_sdiff OnePoint.coe_injective,image_pair]
  rw [← eq] at c
  have h' := c.preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap (image_subset_range _ _)
  rwa [preimage_image_eq _ OnePoint.coe_injective] at h'

lemma Arm.one (a : Arm x y A) (poly : PolySet A) : ∃ d, directions A x = {d} := by
  obtain ⟨r,hr⟩ := poly.localRadius x
  have hx : (x : Sphere) ∈ closure (OnePoint.some '' A \ {(x : Sphere),(y : Sphere)}) := by
    rw [a.remove.2]
    exact Arc.left a
  obtain ⟨_,⟨p,hp,rfl⟩,m,no⟩ := _root_.mem_closure_iff.mp hx (OnePoint.some '' ball x r)
    (OnePoint.isOpen_image_coe.mpr isOpen_ball) ⟨x,mem_ball_self hr.1,rfl⟩
  have ne : p ≠ x := fun e ↦ no (.inl (congrArg OnePoint.some e))
  have hd : unitDir (p-x) ∈ directions A x :=
    ((hr.2 p (mem_ball.mp hp).le).mp (OnePoint.coe_injective.mem_set_image.mp m)).resolve_left
      (fun h ↦ ne h.1)
  refine ⟨_,Subset.antisymm ?_ (singleton_subset_iff.mpr hd)⟩
  intro w hw
  have rr := hr.center (Arm.left a)
  exact a.uniqueRay hw.1 hd.1 hr.1 (image_mono (rr.radial_subset hw))
    (image_mono (rr.radial_subset hd))

lemma rayPoint (h : d ∈ directions A x) (hr : radial A x r) (ht : 0 < t) (lt : t ≤ r) :
    x + t • d ∈ A ∧ x + t • d ≠ x := by
  have dist := radialPoint h.1 ht x
  have rad := (hr.center (Schoenflies.mem_of_mem_localDirs h)).mono ht lt
  refine ⟨rad.radial_subset h (right_mem_segment ..),?_⟩
  intro e
  rw [e,dist_self] at dist
  exact ht.ne dist

lemma distinctDirections (h : A ∩ B ⊆ {x}) : Disjoint (directions A x) (directions B x) := by
  apply Set.disjoint_left.mpr
  rintro d ⟨u,r,hr,s⟩ ⟨_,t,ht,k⟩
  let v := min r t
  have hv : 0 < v := lt_min hr ht
  have xw : x + v • d = x := by
    apply h
    have lower := radialPoint u hv x
    exact ⟨s ((Schoenflies.mem_radial_iff u hr).mpr ⟨lower.le.trans (min_le_left ..),
      .inr (by rw [add_sub_cancel_left,Schoenflies.dir_smul_of_isDirection u hv])⟩),
      k ((Schoenflies.mem_radial_iff u ht).mpr ⟨lower.le.trans (min_le_right ..),
      .inr (by rw [add_sub_cancel_left,Schoenflies.dir_smul_of_isDirection u hv])⟩)⟩
  have dist := radialPoint u hv x
  rw [xw,dist_self] at dist
  exact hv.ne dist

end GroupOptimization.GeneralDeltaIP.Astra.Disk
