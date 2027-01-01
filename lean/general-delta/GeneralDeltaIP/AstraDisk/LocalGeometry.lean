import GeneralDeltaIP.AstraDisk.Spans

/-! # The local Jordan sectors lie on opposite sides -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma Jordan.adjacent (h : Jordan (OnePoint.some '' A)) (hx : x ∈ A)
    (hf : (directions A x).Finite) (hr : radial A x r)
    (reg : Region (OnePoint.some '' A)ᶜ U) :
    ∃ W, sector A x r W ∧ OnePoint.some '' W ⊆ U := by
  have fr : (x : Sphere) ∈ _root_.closure U := by
    rw [h.closure reg]
    exact Or.inr ⟨x,hx,rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,yo⟩ := _root_.mem_closure_iff.mp fr (OnePoint.some '' ball x r)
    (OnePoint.isOpen_image_coe.mpr isOpen_ball) ⟨x,mem_ball_self hr.1,rfl⟩
  obtain ⟨W,hw,hyw⟩ := (hr.data hf).2.2.2 y ⟨hy,fun m ↦ reg.2.1 yo ⟨y,m,rfl⟩⟩
  obtain ⟨_,c,s⟩ := hw.properties hf hr
  refine ⟨W,hw,reg.include (c.image _ OnePoint.continuous_coe.continuousOn) ?_
    ⟨_,yo,_,hyw,rfl⟩⟩
  rintro _ ⟨z,hz,rfl⟩ hz'
  exact (s hz).2 (OnePoint.coe_injective.mem_set_image.mp hz')

lemma Jordan.adjacentPair (h : Jordan (OnePoint.some '' A)) (hx : x ∈ A)
    (hf : (directions A x).Finite) (hr : radial A x r)
    (s : Splits (OnePoint.some '' A)ᶜ U V) :
    ∃ B C, sector A x r B ∧ sector A x r C ∧
      OnePoint.some '' B ⊆ U ∧ OnePoint.some '' C ⊆ V ∧ B ≠ C := by
  obtain ⟨B,hb,sb⟩ := h.adjacent hx hf hr s.region
  obtain ⟨C,hc,sc⟩ := h.adjacent hx hf hr s.symm.region
  refine ⟨B,C,hb,hc,sb,sc,?_⟩
  rintro rfl
  obtain ⟨z,hz⟩ := (hb.properties hf hr).2.1.1
  exact Set.disjoint_left.mp s.apart (sb ⟨_,hz,rfl⟩) (sc ⟨_,hz,rfl⟩)

lemma Jordan.twoDirections (h : Jordan (OnePoint.some '' A)) (hx : x ∈ A)
    (hf : (directions A x).Finite) (hr : radial A x r) :
    twoDirections A x := by
  obtain ⟨U,V,s⟩ := h.partition
  obtain ⟨B,C,hb,hc,_,_,ne⟩ := h.adjacentPair hx hf hr s
  have two : ¬ (directions A x).Subsingleton := by
    intro ha
    have uniq : ∀ B, sector A x r B → B = ball x r \ A := by
      rintro _ (⟨_,e⟩|⟨_,_,hp,_⟩)
      · exact e
      exact (hp.2.2.1 (ha hp.1 hp.2.1)).elim
    exact ne ((uniq _ hb).trans (uniq _ hc).symm)
  obtain ⟨d,hd,w,hw,dw⟩ := Set.not_subsingleton_iff.mp two
  let y := x + r • d
  have yy := ray.arc (x := x) hd.1 hr.1
  have hy : y ∈ A := (hr.center hx).radial_subset hd (right_mem_segment ..)
  obtain ⟨P,Q,p,q,cover,meet⟩ := h.twoArcs ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩ yy.ne
  have small := half_pos hr.1
  have fit : ∀ v ∈ directions A x, ray x v (r/2) ⊆ P ∨ ray x v (r/2) ⊆ Q := by
    intro v hv
    apply p.fit q meet (ray.arc hv.1 small)
    · rw [cover]
      exact image_mono (((hr.center hx).mono small (half_le_self hr.1.le)).radial_subset hv)
    intro mem
    have le := ((Schoenflies.mem_radial_iff hv.1 small).mp
      (OnePoint.coe_injective.mem_set_image.mp mem)).1
    rw [radialPoint hd.1 hr.1] at le
    exact (half_lt_self hr.1).not_ge le
  refine ⟨d,w,dw,Subset.antisymm ?_ (insert_subset hd (singleton_subset_iff.mpr hw))⟩
  intro v hv
  rcases fit v hv with vm|vm <;> rcases fit d hd with dm|dm <;> rcases fit w hw with wm|wm
  all_goals first
    | exact .inl (p.uniqueRay hv.1 hd.1 small vm dm)
    | exact .inl (q.uniqueRay hv.1 hd.1 small vm dm)
    | exact .inr (p.uniqueRay hv.1 hw.1 small vm wm)
    | exact .inr (q.uniqueRay hv.1 hw.1 small vm wm)
    | exact (dw (p.uniqueRay hd.1 hw.1 small dm wm)).elim
    | exact (dw (q.uniqueRay hd.1 hw.1 small dm wm)).elim

theorem jordanSectors : JordanSectors := by
  intro S hs h x hx
  have hf := directions_finite hs x
  obtain ⟨t,ht⟩ := local_radius hs hx
  have two := h.twoDirections hx hf ((radial.iff hx).mpr ht)
  refine ⟨two,?_⟩
  intro r hr U V s
  obtain ⟨B,C,hb,hc,sb,sc,ne⟩ := h.adjacentPair hx hf hr s
  obtain ⟨d,w,dw,eq⟩ := two
  rcases hb.pair dw eq with rfl|rfl <;> rcases hc.pair dw eq with rfl|rfl
  · exact (ne rfl).elim
  · exact ⟨d,w,dw,eq,sb,sc⟩
  · exact ⟨w,d,dw.symm,eq.trans (pair_comm ..),sb,sc⟩
  exact (ne rfl).elim

theorem localGeometry : LocalGeometry := ⟨smallSectors,jordanSectors,edgeSides,vertexSectors⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
