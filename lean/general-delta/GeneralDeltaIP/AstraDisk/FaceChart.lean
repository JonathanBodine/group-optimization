import GeneralDeltaIP.AstraDisk.DrawingSectors

/-! # Deleting the point at infinity preserves faces and finite incidences -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

open scoped OnePoint

lemma Region.isOpen (h : Region V U) (ho : IsOpen V) : IsOpen U := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨m,e⟩ := movePole z
  let f := m.symm ∘ inversionChart 0 ∘ (OnePoint.some : Plane → Sphere)
  have eq : f 0 = z := by
    have e₀ : inversionChart 0 (OnePoint.some (0 : Plane)) = ∞ := by
      have d := (inversionChart 0).symm_apply_apply ∞
      exact d
    simp [f,e₀,← m.eq_symm_apply.mpr e]
  have cont : Continuous f :=
    m.symm.continuous.comp ((inversionChart 0).continuous.comp OnePoint.continuous_coe)
  have op : IsOpenMap f :=
    m.symm.isOpenMap.comp ((inversionChart 0).isOpenMap.comp OnePoint.isOpenEmbedding_coe.isOpenMap)
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (ho.preimage cont) 0 (by
    rw [mem_preimage,eq]; exact h.2.1 hz)
  have hit : z ∈ f '' ball 0 r := ⟨0,mem_ball_self hr,eq⟩
  exact ⟨_,h.include (((convex_ball (0 : Plane) r).isConnected
    ⟨_,mem_ball_self hr⟩).image f cont.continuousOn) (image_subset_iff.mpr sub)
    ⟨_,hz,hit⟩,op _ isOpen_ball,hit⟩

lemma PolySet.openComplement (p : PolySet A) : IsOpen (OnePoint.some '' A)ᶜ := by
  obtain ⟨S,hs,rfl⟩ := p.pieces
  have k : IsCompact (carrier S) := hs.isCompact_biUnion fun _ _ ↦ Schoenflies.isCompact_segment ..
  exact (k.image OnePoint.continuous_coe).isClosed.isOpen_compl

lemma Region.plane (p : PolySet A) (h : Region (OnePoint.some '' A)ᶜ U)
    (hx : (x : Sphere) ∈ U) : finitePart U = faceAt A x := by
  have off : x ∉ A := fun m ↦ h.2.1 hx ⟨_,m,rfl⟩
  have one : finitePart U ⊆ Aᶜ := fun _ hu ha ↦ h.2.1 hu ⟨_,ha,rfl⟩
  have con := finitePart_connected (h.isOpen p.openComplement) h.1.2
  refine Subset.antisymm (con.subset_connectedComponentIn hx one) (image_subset_iff.mp ?_)
  have c : IsConnected (faceAt A x) := ⟨⟨x,mem_connectedComponentIn off⟩,
    isPreconnected_connectedComponentIn⟩
  apply h.include (c.image _ OnePoint.continuous_coe.continuousOn) _
    ⟨_,hx,x,mem_connectedComponentIn off,rfl⟩
  rintro _ ⟨z,hz,rfl⟩ m
  exact connectedComponentIn_subset _ _ hz (OnePoint.coe_injective.mem_set_image.mp m)

lemma Region.face (p : PolySet A) (h : Region (OnePoint.some '' A)ᶜ U) :
    ∃ x ∈ Aᶜ, finitePart U = faceAt A x := by
  have ho := h.isOpen p.openComplement
  obtain ⟨z,hz⟩ := h.1.1
  obtain ⟨_,hz,x,rfl⟩ := _root_.mem_closure_iff.mp (OnePoint.denseRange_coe z) U ho hz
  exact ⟨x,fun m ↦ h.2.1 hz ⟨_,m,rfl⟩,h.plane p hz⟩

lemma regionOf {z : Sphere} (hz : z ∈ U) : Region U (connectedComponentIn U z) := by
  have m := mem_connectedComponentIn hz
  refine ⟨⟨⟨_,m⟩,isPreconnected_connectedComponentIn⟩,connectedComponentIn_subset _ _,?_⟩
  intro W c sub inc
  exact Subset.antisymm (c.2.subset_connectedComponentIn (sub m) inc) sub

theorem faceChart : FaceChart := by
  intro A p P
  change PolySet A at p
  refine ⟨⟨fun _ h ↦ Region.face p h,?_,?_⟩,?_⟩
  · intro U u V v e
    obtain ⟨x,hx,eq⟩ := Region.face p u
    have m : x ∈ finitePart U := eq.ge (mem_connectedComponentIn hx)
    have n : x ∈ finitePart V := e.le m
    exact Subset.antisymm (Region.include v u.1 u.2.1 ⟨_,n,m⟩)
      (Region.include u v.1 v.2.1 ⟨_,m,n⟩)
  · rintro _ ⟨x,hx,rfl⟩
    have off : (x : Sphere) ∈ (OnePoint.some '' A)ᶜ :=
      fun h ↦ hx (OnePoint.coe_injective.mem_set_image.mp h)
    exact ⟨_,regionOf off,(regionOf off).plane p (mem_connectedComponentIn off)⟩
  intro U h x
  exact ⟨fun m ↦ ⟨h.face p,OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage
      m⟩, fun m ↦ closure_minimal (preimage_mono subset_closure)
        (isClosed_closure.preimage OnePoint.continuous_coe) m.2⟩

theorem drawingGeometry : DrawingGeometry := ⟨localGeometry,faceChart,drawingSectors⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
