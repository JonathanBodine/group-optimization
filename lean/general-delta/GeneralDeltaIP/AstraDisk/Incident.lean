import GeneralDeltaIP.AstraDisk.Local

/-! # Sectors and global components next to vertices -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma sector.properties (hf : (directions A x).Finite) (hr : radial A x r)
    (hw : sector A x r B) : IsOpen B ∧ IsConnected B ∧ B ⊆ ball x r \ A :=
  (hr.data hf).2.1 B hw

lemma sector.inFace (hf : (directions A x).Finite) (hr : radial A x r)
    (hw : sector A x r B) (hy : y ∈ B) : B ⊆ faceAt A y := by
  have prop := hw.properties hf hr
  exact prop.2.1.2.subset_connectedComponentIn hy fun _ h ↦ (prop.2.2 h).2

lemma sides_iff (hf : (directions A x).Finite) (hr : radial A x r) (hy : y ∈ ball x r) :
    C ∈ sides A y ↔ ∃ W, sector A x r W ∧ y ∈ closure W ∧ ∃ p ∈ W, C = faceAt A p := by
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,hy'⟩
    let T := {W | sector A x r W ∧ ∃ q ∈ W, faceAt A p = faceAt A q}
    have ft : T.Finite := (hr.data hf).1.subset fun _ h ↦ h.1
    have cl : IsClosed (⋃ W ∈ T, closure W) :=
      ft.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have sub : ball x r ∩ faceAt A p ⊆ ⋃ W ∈ T, closure W := by
      rintro q ⟨hq,mem⟩
      obtain ⟨W,hw,hqw⟩ := (hr.data hf).2.2.2 q ⟨hq,connectedComponentIn_subset _ _ mem⟩
      exact mem_iUnion₂.mpr ⟨W,⟨hw,q,hqw,connectedComponentIn_eq mem⟩,subset_closure hqw⟩
    obtain ⟨W,⟨hw,h⟩,hyw⟩ :=
      mem_iUnion₂.mp (closure_minimal sub cl (isOpen_ball.inter_closure ⟨hy,hy'⟩))
    exact ⟨W,hw,hyw,h⟩
  rintro ⟨W,hw,hyw,p,hp,rfl⟩
  exact ⟨⟨p,((hw.properties hf hr).2.2 hp).2,rfl⟩,closure_mono (hw.inFace hf hr hp) hyw⟩

lemma sector.touches (hf : (directions A x).Finite) (hr : radial A x r)
    (hw : sector A x r B) : x ∈ closure B := by
  by_cases hx : x ∈ A
  · obtain ⟨p,⟨hp,hpa⟩,e⟩ := hw.component hf hr hx
    subst B
    
    exact closure_mono ((hr.center hx).openSegment_subset_connectedComponentIn hp hpa)
      (segment_subset_closure_openSegment (left_mem_segment ..))
  apply subset_closure
  rcases hw with ⟨_,rfl⟩|⟨d,w,h,_⟩
  · exact ⟨mem_ball_self hr.1,hx⟩
  exact (hx (Schoenflies.mem_of_mem_localDirs h.1)).elim

lemma radialPoint (hd : ‖d‖ = 1) (ht : 0 < t) (x : Plane) :
    dist (x + t • d) x = t := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hd,Real.norm_of_nonneg ht.le,mul_one]

theorem vertexSectors : VertexSectors := by
  intro S hs G x r hr
  have hf := directions_finite hs x
  constructor
  · intro W hw
    obtain ⟨p,hp⟩ := (hw.properties hf hr).2.1.1
    exact ⟨_,(sides_iff hf hr (mem_ball_self hr.1)).mpr
      ⟨W,hw,hw.touches hf hr,p,hp,rfl⟩,hw.inFace hf hr hp⟩
  intro d hd t ht lt y F
  exact sides_iff hf hr (mem_ball.mpr (by rw [radialPoint hd.1 ht]; exact lt))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
