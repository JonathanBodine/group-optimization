import GeneralDeltaIP.AstraDisk.RimTriangle

/-! # Uniform avoidance for the shrinking triangle -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma tri.across : tri x y z = ⋃ d ∈ seg x y, seg z d :=
  (tri.cycle.trans tri.cycle).trans tri.cover

lemma tri.eventually {P : Plane → Prop} (h : ∀ᶠ u in 𝓝 x, P u) :
    ∀ᶠ y in 𝓝 x, ∀ u ∈ seg x y, P u := by
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact fun _ hu ↦ s ((convex_ball x r).segment_subset (mem_ball_self hr) hy hu)

lemma tri.near (ho : IsOpen A) (inc : seg x z ⊆ A) :
    ∀ᶠ y in 𝓝 x, tri x y z ⊆ A := by
  rw [seg,segment_symm] at inc
  filter_upwards [tri.eventually (segNear ho inc)] with y h
  rw [tri.across]
  exact iUnion₂_subset h

lemma clearEnds (ne : x ≠ z) (inc : seg x z ∩ A ⊆ {x,z}) :
    sight x z ∉ directions A x := by
  let p := AffineMap.lineMap x z (1/2 : ℝ)
  have px : p ≠ x := fun eq ↦ (show (1/2 : ℝ) ≠ 0 by norm_num)
    (AffineMap.lineMap_injective ℝ ne (eq.trans (AffineMap.lineMap_apply_zero ..).symm))
  have m : p ∈ seg x z := by
    rw [seg,segment_eq_image_lineMap]
    exact ⟨1/2,by constructor <;> norm_num,rfl⟩
  have part : seg x p ⊆ seg x z := (convex_segment ..).segment_subset (left_mem_segment ..) m
  have avoid : seg x p ∩ A ⊆ {x} := by
    rintro y ⟨hy,mem⟩
    rcases inc ⟨part hy,mem⟩ with e|e
    · exact e
    have h : z ∈ seg x p := (mem_singleton_iff.mp e) ▸ hy
    rw [seg,segment_eq_image_lineMap] at h
    obtain ⟨t,ht,eq⟩ := h
    have e : AffineMap.lineMap x z (t * (1/2 : ℝ)) = z := by
      refine Eq.trans ?_ eq
      unfold p
      simp only [AffineMap.lineMap_apply_module',add_sub_cancel_right,mul_smul]
    have f := AffineMap.lineMap_injective ℝ ne (e.trans (AffineMap.lineMap_apply_one ..).symm)
    linarith [ht.2]
  rw [show sight x z = unitDir (p-x) from (sameDir m px).symm]
  exact clearDir px avoid

lemma thinAvoid (p : PolySet A) (ne : x ≠ z) (inc : seg x z ∩ A ⊆ {x,z})
    (hD : directions A x ⊆ D) (off : sight x z ∉ D) :
    ∀ᶠ y in 𝓝 x, Allows D (sight x y) (sight x z) →
      tri x y z ∩ A ⊆ seg x y ∪ {z} := by
  have endOff : sight z x ∉ directions A z :=
    clearEnds ne.symm (by rw [seg,segment_symm,pair_comm z]; exact inc)
  have good := (dirNear ne).preimage_mem_nhds
    ((p.dirs z).isClosed.isOpen_compl.mem_nhds endOff)
  obtain ⟨r,hr⟩ := p.localRadius x
  obtain ⟨t,ht⟩ := p.localRadius z
  have clear : seg x z ⊆ (A \ (ball x r ∪ ball z t))ᶜ := by
    intro u hu m
    apply m.2
    rcases inc ⟨hu,m.1⟩ with e|e
    · exact .inl (e.symm ▸ mem_ball_self hr.1)
    exact .inr ((mem_singleton_iff.mp e).symm ▸ mem_ball_self ht.1)
  have ho : IsOpen (A \ (ball x r ∪ ball z t))ᶜ := (p.compact.diff (isOpen_ball.union isOpen_ball)).isClosed.isOpen_compl
  filter_upwards [tri.near ho clear,tri.eventually good] with y sub avoid
  intro angles u inter
  obtain ⟨m,mem⟩ := inter
  have b : u ∈ ball x r ∪ ball z t := by_contra fun no ↦ sub m ⟨mem,no⟩
  rcases b with b|b
  · left
    by_contra no
    rcases (hr.2 u (mem_ball.mp b).le).mp mem with ⟨e,_⟩|h
    · exact no (e.symm ▸ left_mem_segment ..)
    exact angles.exclude off m no (hD h)
  right
  by_contra no
  obtain ⟨v,hv,uv⟩ := mem_iUnion₂.mp (tri.across.le m)
  have hd := ((ht.2 u (mem_ball.mp b).le).mp mem).resolve_left (fun k ↦ no k.1)
  rw [sameDir uv no] at hd
  exact avoid v hv hd

end GroupOptimization.GeneralDeltaIP.Astra.Disk
