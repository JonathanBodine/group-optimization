import GeneralDeltaIP.AstraDisk.FaceChart

/-! # Openness of straight visibility past polygonal obstacles -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma PolySet.compact (p : PolySet A) : IsCompact A := by
  obtain ⟨S,hs,rfl⟩ := p.pieces
  exact hs.isCompact_biUnion fun _ _ ↦ Schoenflies.isCompact_segment ..

lemma segNear (ho : IsOpen A) (sub : seg x y ⊆ A) :
    ∀ᶠ z in 𝓝 y, seg x z ⊆ A := by
  let f : Plane × unitInterval → Plane := fun q ↦ AffineMap.lineMap x q.1 (q.2 : ℝ)
  have cont : Continuous f := by unfold f; simp only [AffineMap.lineMap_apply_module']; fun_prop
  have closed := isClosedMap_fst_of_compactSpace _ (ho.isClosed_compl.preimage cont)
  have out : y ∈ (Prod.fst '' (f ⁻¹' Aᶜ))ᶜ := by
    rintro ⟨⟨z,t⟩,h,rfl⟩
    apply h
    apply sub
    rw [seg,segment_eq_image_lineMap]
    exact ⟨t,t.property,rfl⟩
  filter_upwards [closed.isOpen_compl.mem_nhds out] with z hz
  rw [seg,segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩
  exact by_contra fun no ↦ hz ⟨⟨z,⟨t,ht⟩⟩,no,rfl⟩

lemma dirNear (ne : y ≠ x) :
    ContinuousAt (fun z : Plane ↦ unitDir (z-x)) y := by
  have cont : ContinuousAt (fun z ↦ z-x) y := continuousAt_id.sub continuousAt_const
  exact (cont.norm.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))).smul cont

lemma sameDir (m : z ∈ seg x y) (ne : z ≠ x) :
    unitDir (z-x) = unitDir (y-x) := by
  rw [seg,segment_eq_image_lineMap] at m
  obtain ⟨t,ht,rfl⟩ := m
  have pos := ht.1.lt_of_ne (by rintro rfl; simp at ne)
  rw [AffineMap.lineMap_apply_module',add_sub_cancel_right]
  exact Schoenflies.dir_smul_pos pos _

lemma clearDir (ne : y ≠ x) (sub : seg x y ∩ A ⊆ {x}) :
    unitDir (y-x) ∉ directions A x := by
  rintro ⟨hd,r,hr,inc⟩
  let d := unitDir (y-x)
  have pos : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have hx : x + ‖y-x‖ • d = y := by
    change x + ‖y-x‖ • dir (y-x) = y
    rw [Schoenflies.smul_norm_dir (sub_ne_zero.mpr ne)]
    abel
  let t := min r ‖y-x‖
  have ht := lt_min hr pos
  have dist := radialPoint hd ht x
  have h : ∀ u : ℝ, t ≤ u → x + t • d ∈ seg x (x + u • d) := by
    intro u le
    exact (Schoenflies.mem_radial_iff hd (ht.trans_le le)).mpr
      ⟨dist.le.trans le,.inr (by rw [add_sub_cancel_left,Schoenflies.dir_smul_of_isDirection hd ht])⟩
  have hy := h ‖y-x‖ (min_le_right ..)
  rw [hx] at hy
  have eq : x + t • d = x := sub ⟨hy,inc (h r (min_le_left ..))⟩
  change Dist.dist (x + t • d) x = t at dist
  rw [eq,dist_self] at dist
  exact ht.ne dist

lemma PolySet.sight (p : PolySet A) (ne : y ≠ x) (sub : seg x y ∩ A ⊆ {x}) :
    ∀ᶠ z in 𝓝 y, seg x z ∩ A ⊆ {x} := by
  obtain ⟨r,hr⟩ := p.localRadius x
  have avoid : seg x y ⊆ (A \ ball x r)ᶜ := by
    intro u hu m
    have eq : u = x := sub ⟨hu,m.1⟩
    exact m.2 (eq.symm ▸ mem_ball_self hr.1)
  have h := segNear ((p.compact.diff isOpen_ball).isClosed.isOpen_compl) avoid
  have k := (dirNear ne).preimage_mem_nhds
    ((p.dirs x).isClosed.isOpen_compl.mem_nhds (clearDir ne sub))
  filter_upwards [h,k] with z hz he
  rintro w ⟨hw,m⟩
  by_contra off
  have b : w ∈ ball x r := by_contra fun no ↦ hz hw ⟨m,no⟩
  have dir := ((hr.2 _ (mem_ball.mp b).le).mp m).resolve_left (fun e ↦ off e.1)
  rw [sameDir hw off] at dir
  exact he dir

end GroupOptimization.GeneralDeltaIP.Astra.Disk
