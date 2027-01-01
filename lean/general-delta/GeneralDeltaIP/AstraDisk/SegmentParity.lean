import GeneralDeltaIP.AstraDisk.Flip

/-! # Straight-segment case of crossing parity -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma segmentParity (hs : S.Finite) (h : Jordan (OnePoint.some '' carrier S))
    (s : Splits (OnePoint.some '' carrier S)ᶜ U V)
    (hx : x ∉ carrier S) (hy : y ∉ carrier S) (ne : x ≠ y)
    (hf : (seg x y ∩ carrier S).Finite) (htips : Disjoint (seg x y) (tips S)) :
    ((x : Sphere) ∈ U ↔ (y : Sphere) ∈ U) ↔ Even (seg x y ∩ carrier S).ncard := by
  let f : ℝ → Plane := AffineMap.lineMap x y
  let T := Icc (0 : ℝ) 1 ∩ f ⁻¹' carrier S
  let P := fun t : ℝ ↦ (f t : Sphere) ∈ U
  have hi : Function.Injective f := AffineMap.lineMap_injective ℝ ne
  have cont : Continuous f := by
    unfold f
    fun_prop
  have image : f '' T = seg x y ∩ carrier S := by
    rw [seg,segment_eq_image_lineMap]
    exact Set.image_inter_preimage _ _ _
  have ft : T.Finite := (show (f '' T).Finite by rwa [image]).of_finite_image hi.injOn
  have f0 : f 0 = x := AffineMap.lineMap_apply_zero ..
  have f1 : f 1 = y := AffineMap.lineMap_apply_one ..
  have off0 : (0 : ℝ) ∉ T := fun a ↦ hx (f0 ▸ (show f 0 ∈ carrier S from a.2))
  have off1 : (1 : ℝ) ∉ T := fun a ↦ hy (f1 ▸ (show f 1 ∈ carrier S from a.2))
  rw [← image,Set.ncard_image_of_injective T hi,← f0,← f1]
  have sub : Icc (0 : ℝ) 1 ∩ T = T := inter_eq_right.mpr inter_subset_left
  suffices aux : (P 0 ↔ P 1) ↔ Even (Icc (0 : ℝ) 1 ∩ T).ncard from by rwa [sub] at aux
  apply intervalParity T ft P (Icc 0 1) _ _ 0 1 zero_le_one Subset.rfl off0 off1
  · intro I lim con miss a ha b hb
    apply gapSame s (con.image f cont.continuousOn) _ (mem_image_of_mem f ha) (mem_image_of_mem f hb)
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ mem
    exact Set.disjoint_left.mp miss hu ⟨lim hu,mem⟩
  intro z hz a b az zb bounds cut
  have inter := image.le (mem_image_of_mem f hz)
  obtain ⟨r,hr,flip⟩ := nearFlip hs h s inter.2 (Set.disjoint_left.mp htips inter.1)
  obtain ⟨δ,pos,small⟩ := Metric.continuous_iff.mp cont z r hr
  obtain ⟨ε,ep,le⟩ := exists_between (lt_min pos
    (lt_min (sub_pos.mpr az) (sub_pos.mpr zb)))
  obtain ⟨eδ,ea,eb⟩ := (show ε < δ ∧ ε < z-a ∧ ε < b-z by simpa [lt_min_iff] using le)
  have inside : ∀ u ∈ Icc a b, u ≠ z → dist u z < δ → f u ∈ ball (f z) r \ carrier S :=
    fun u hu nz lt ↦ ⟨small _ lt,fun m ↦ nz (cut.le ⟨hu,bounds hu,m⟩)⟩
  have left : z - ε ∈ Icc a b := ⟨by linarith,by linarith⟩
  have right : z + ε ∈ Icc a b := ⟨by linarith,by linarith⟩
  refine ⟨z - ε,⟨left.1,by linarith⟩,z + ε,⟨by linarith,right.2⟩,
    flip _ (inside _ left (by linarith) ?_) _ (inside _ right (by linarith) ?_) ?_⟩
  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  simp only [f,AffineMap.lineMap_apply_module',add_smul,sub_smul]
  abel

end GroupOptimization.GeneralDeltaIP.Astra.Disk
