import GeneralDeltaIP.AstraDisk.Arm

/-! # Every interior point of an embedded edge is nonbranching -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

lemma sub_plane (sub : U ⊆ OnePoint.some '' A) : ∃ T : Set Plane, OnePoint.some '' T = U := by
  exact ⟨_,image_preimage_eq_of_subset (sub.trans (image_subset_range _ _))⟩

lemma Arm.bisect (a : Arm x y A) (poly : PolySet A) (m : z ∈ A \ {x,y}) :
    ∃ B C, Arm x z B ∧ Arm y z C ∧ B ∪ C = A ∧ B ∩ C = {z} ∧ PolySet B ∧ PolySet C := by
  obtain ⟨P,Q,p,q,un,hit⟩ := Arc.split a (a.inside m)
  obtain ⟨B,rfl⟩ := sub_plane (subset_union_left.trans un.le)
  obtain ⟨C,rfl⟩ := sub_plane (subset_union_right.trans un.le)
  have eq : B ∪ C = A := OnePoint.coe_injective.image_injective (by rw [image_union,un])
  have meet : B ∩ C = {z} := OnePoint.coe_injective.image_injective
    (by rw [image_inter OnePoint.coe_injective,hit,image_singleton])
  rw [PolySet,← un] at poly
  have pp := poly.clip p.closed q.closed (by rw [hit]; simp)
  rw [union_comm] at poly
  exact ⟨B,C,p,q,eq,meet,pp,poly.clip q.closed p.closed (by rw [inter_comm,hit]; simp)⟩

lemma Arm.two (a : Arm x y A) (poly : PolySet A) (m : z ∈ A \ {x,y}) :
    twoDirections A z := by
  obtain ⟨B,C,b,c,un,hit,p,q⟩ := a.bisect poly m
  obtain ⟨d,hd⟩ := Arm.one b.reverse p
  obtain ⟨w,hw⟩ := Arm.one c.reverse q
  have dis := distinctDirections hit.le
  rw [hd,hw] at dis
  refine ⟨d,w,by simpa using dis,?_⟩
  rw [← un,PolySet.unionDirs p q,hd,hw,singleton_union]

lemma Drawing.trace (g : Drawing a b J W) (e : E) :
    J e \ W = J e \ {a e,b e} := by
  rw [← g.vertices]
  ext p
  simp

lemma Drawing.interior (g : Drawing a b J W) (e : E) : IsConnected (J e \ W) := by
  rw [g.trace]
  exact Arm.openTrace (g.edge e).2

lemma Drawing.unique (g : Drawing a b J W) {e f : E} (he : x ∈ J e \ W) (hf : x ∈ J f) :
    e = f := by
  by_contra ne
  exact he.2 (g.meet e f ne ⟨he.1,hf⟩)

lemma Drawing.two [Finite E] (g : Drawing a b J W) {e : E} (he : x ∈ J e \ W) :
    twoDirections (drawn J W) x := by
  have pair := Arm.two (g.edge e).2 (g.edge e).1 (show x ∈ J e \ {a e,b e} by
    rw [← g.trace]; exact he)
  have eq : directions (drawn J W) x = directions (J e) x := by
    rw [g.dirs]
    refine Subset.antisymm ?_ (subset_iUnion (fun f ↦ directions (J f) x) e)
    intro d hd
    obtain ⟨f,hf⟩ := mem_iUnion.mp hd
    have eq := g.unique he (Schoenflies.mem_of_mem_localDirs hf)
    exact eq.symm ▸ hf
  unfold twoDirections
  rw [eq]
  exact pair

lemma PolySet.sidePair (h : PolySet A) (pair : twoDirections A x) : ∃ L R, sides A x = {L,R} := by
  obtain ⟨r,hr⟩ := h.localRadius x
  obtain ⟨S,hs,rfl⟩ := h.pieces
  obtain ⟨d,w,ne,eq⟩ := pair
  obtain ⟨F,G,h,_,_⟩ := (edgeSides S hs).1 x r d w hr ne eq
  exact ⟨F,G,h⟩

theorem Drawing.faces [Finite E] (g : Drawing a b J W) : ∃ L R, TwoFaces J W L R := by
  choose z hz using fun e ↦ (g.interior e).1
  choose L R eq using fun e ↦ g.poly.sidePair (g.two (hz e))
  refine ⟨L,R,?_⟩
  intro e x hx
  obtain ⟨S,hs,un⟩ := g.poly.pieces
  rw [← eq e,← un]
  exact (edgeSides S hs).2 _ (g.interior e).2 (fun p hp ↦ by rw [un]; exact g.two hp)
    x hx _ (hz e)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
