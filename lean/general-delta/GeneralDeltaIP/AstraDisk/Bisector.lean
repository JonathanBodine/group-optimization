import GeneralDeltaChallenges.AstraDiskRedraw
import GeneralDeltaIP.AstraDisk.Sight

/-! # Two convex subsectors separated by the angular bisector -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

lemma bisector (hd : ‖d‖ = 1) (hw : ‖w‖ = 1) (ne : d ≠ w) :
    0 < det d (perp (d-w)) ∧ 0 < det (perp (d-w)) w := by
  have h : 0 < ‖d-w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  rw [norm_sub_sq_real,hd,hw] at h
  rw [det_perp_right,det_perp_left,inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,hd,hw]
  constructor <;> linarith

lemma wedgeChoice (hd : ‖d‖ = 1) (hw : ‖w‖ = 1) (ne : d ≠ w) (h : A ∈ 𝓝 y) :
    ∃ z ∈ A, 0 < det d (z-y) ∧ 0 < det (z-y) w := by
  let f : ℝ → Plane := fun t ↦ y + t • perp (d-w)
  have cont : Continuous f := by unfold f; fun_prop
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (cont.continuousAt (x := 0) (show A ∈ 𝓝 (f 0) by simpa [f]))
  obtain ⟨t,ht,lt⟩ := exists_between hr
  refine ⟨f t,sub (mem_ball.mpr (by rwa [dist_zero_right,Real.norm_of_nonneg ht.le])),?_⟩
  obtain ⟨p,q⟩ := bisector hd hw ne
  simp only [f,add_sub_cancel_left,det_smul_right,det_smul_left]
  exact ⟨mul_pos ht p,mul_pos ht q⟩

lemma sight.radial (x y : Plane) : ‖x-y‖ • sight y x = x-y := by
  by_cases eq : x = y
  · simp [eq]
  exact Schoenflies.smul_norm_dir (sub_ne_zero.mpr eq)

lemma sight.norm (ne : y ≠ x) : ‖sight y x‖ = 1 := isDirection_dir (sub_ne_zero.mpr ne.symm)

lemma sight.positivity (h : 0 < det (sight y x) d) : 0 < det (x-y) d := by
  have ne : x ≠ y := by
    intro e
    simp [e,sight,unitDir,det] at h
  rw [← sight.radial x y,det_smul_left]
  exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) h

lemma sight.inward (h : 0 < det d (sight y x)) : 0 < det d (x-y) := by
  have ne : x ≠ y := by
    intro e
    simp [e,sight,unitDir,det] at h
  rw [← sight.radial x y,det_smul_right]
  exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) h

lemma segmentVector (m : w ∈ seg x z) : ∃ t ∈ Icc (0:ℝ) 1,
    w-y = (1-t) • (x-y) + t • (z-y) := by
  rw [seg,segment_eq_image_lineMap] at m
  obtain ⟨t,ht,rfl⟩ := m
  refine ⟨t,ht,?_⟩
  rw [AffineMap.lineMap_apply_module',sub_smul,one_smul]
  simp only [smul_sub]
  abel

lemma sectorPos (h : 0 < det (sight y x) (z-y)) (m : w ∈ seg x z) :
    (w ≠ z → 0 < det (w-y) (z-y)) ∧ (w ≠ x → 0 < det (sight y x) (w-y)) := by
  obtain ⟨t,ht,eq⟩ := segmentVector (y := y) m
  constructor
  · intro ne
    have lt := ht.2.lt_of_ne fun e ↦ ne (by
      rw [e] at eq; simp at eq; exact eq)
    rw [eq,det_add_left,det_smul_left,det_smul_left,det_self,mul_zero,add_zero]
    exact mul_pos (sub_pos.mpr lt) (sight.positivity h)
  intro ne
  have pos := ht.1.lt_of_ne fun e ↦ ne (by
    rw [← e] at eq; simp at eq; exact eq)
  have zero : det (sight y x) (x-y) = 0 := by
    change det (‖x-y‖⁻¹ • (x-y)) _ = 0
    simp
  rw [eq,det_add_right,det_smul_right,det_smul_right,zero,mul_zero,zero_add]
  exact mul_pos pos h

lemma sectorNeg (h : 0 < det (z-y) (sight y x)) (m : w ∈ seg x z) :
    (w ≠ z → 0 < det (z-y) (w-y)) ∧ (w ≠ x → 0 < det (w-y) (sight y x)) := by
  obtain ⟨t,ht,eq⟩ := segmentVector (y := y) m
  constructor
  · intro ne
    have lt := ht.2.lt_of_ne fun e ↦ ne (by
      rw [e] at eq; simp at eq; exact eq)
    rw [eq,det_add_right,det_smul_right,det_smul_right,det_self,mul_zero,add_zero]
    exact mul_pos (sub_pos.mpr lt) (sight.inward h)
  intro ne
  have pos := ht.1.lt_of_ne fun e ↦ ne (by
    rw [← e] at eq; simp at eq; exact eq)
  have zero : det (x-y) (sight y x) = 0 := by
    change det _ (‖x-y‖⁻¹ • (x-y)) = 0
    simp
  rw [eq,det_add_left,det_smul_left,det_smul_left,zero,mul_zero,zero_add]
  exact mul_pos pos h

end GroupOptimization.GeneralDeltaIP.Astra.Disk
