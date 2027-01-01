import GeneralDeltaIP.AstraDisk.ExteriorSides
import GeneralDeltaIP.AstraDisk.Exit

/-! # Truncating all incident arms at one small convex disk -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

structure Trim (U : Set Sphere) (A : Set Plane) (x y p : Plane) (B : Set Plane) : Prop where
  point : p ∈ lip U
  tail : PolySet B
  arc : Arm p y B
  meet : B ∩ shade U = {p}
  old : A = seg x p ∪ B
  stub : seg x p ⊆ shade U

lemma Trim.sub (h : Trim U A x y z B) : B ⊆ A := subset_union_right.trans h.old.ge
lemma Trim.tip (h : Trim U A x y z B) : z ∈ A := h.sub (Arm.left h.arc)
lemma Trim.cover (h : Trim U A x y z B) : A ⊆ shade U ∪ B :=
  h.old.le.trans (union_subset_union h.stub Subset.rfl)

lemma Arm.trim (arm : Arm x y A) (p : PolySet A) (dom : PDomain U)
    (convex : Convex ℝ (shade U)) (inside : (x : Sphere) ∈ U) (out : y ∉ shade U)
    (loc : ∀ z ∈ A ∩ shade U, seg x z ⊆ A) :
    ∃ z B, Trim U A x y z B := by
  obtain ⟨z,hz,B,sub,q,b,hit,off⟩ := arm.tail p dom inside out
  have h := lip_sub hz
  have ne : x ≠ z := fun e ↦ off (e.symm ▸ Arm.left b)
  have stub : seg x z ⊆ shade U := convex.segment_subset (subset_closure inside) h
  have all := union_subset (loc z ⟨sub (Arm.left b),h⟩) sub
  have new : Arm x y (seg x z ∪ B) := by
    rw [Arm,image_union]
    refine (straightArm ne).concatenate b ?_ ?_
    · rintro _ ⟨u,hu,rfl⟩ hb
      exact congrArg OnePoint.some (mem_singleton_iff.mp (hit.le
        ⟨OnePoint.coe_injective.mem_set_image.mp hb,stub hu⟩))
    rw [← image_union]
    exact (PolySet.union (PTrace.segment _ _) q).omit
  exact ⟨z,B,hz,q,b,hit,(OnePoint.coe_injective.image_injective
    (new.eq_of_subset arm (image_mono all))).symm,stub⟩

lemma PolySet.germ (p : PolySet A) (x : Plane) :
    ∀ᶠ y in 𝓝 x, y ∈ A → seg x y ⊆ A := by
  obtain ⟨r,hr⟩ := p.localRadius x
  filter_upwards [Metric.ball_mem_nhds x hr.1] with y hy
  intro m
  rcases (hr.2 _ (mem_ball.mp hy).le).mp m with ⟨e,h⟩|hd
  · simp [e,seg,h]
  have atx := Schoenflies.mem_of_mem_localDirs hd
  have inc := (hr.center atx).radial_subset hd
  have fy : y ∈ seg x (x + r • unitDir (y-x)) :=
    (Schoenflies.mem_radial_iff hd.1 hr.1).mpr ⟨(mem_ball.mp hy).le,.inr rfl⟩
  exact ((convex_segment ..).segment_subset (left_mem_segment ..) fy).trans inc

lemma smallConvex (h : A ∈ 𝓝 x) :
    ∃ U, PDomain U ∧ (x : Sphere) ∈ U ∧ closure U ⊆ OnePoint.some '' A ∧
      Convex ℝ (shade U) := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨U,p,inc,eq,_,m⟩ := boxDisk x (half_pos hr)
  refine ⟨U,p,m,inc.trans (image_mono ?_),by rw [eq]; exact convex_closedSquare ..⟩
  intro z hz
  apply sub
  rw [mem_ball,dist_eq_norm]
  have upper : supNorm (z-x) ≤ r/2 := hz
  have le := norm_le_sqrt_two_mul_supNorm (z-x)
  have sq : Real.sqrt 2 < 2 := by norm_num
  exact le.trans_lt ((mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ Real.sqrt 2)).trans_lt
    ((mul_lt_mul_of_pos_right sq (half_pos hr)).trans_eq (by ring)))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
