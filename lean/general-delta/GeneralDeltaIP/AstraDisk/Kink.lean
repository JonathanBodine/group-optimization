import GeneralDeltaIP.AstraDisk.ContourMap
import GeneralDeltaIP.AstraDisk.Side

/-! # The broken line at each port locally separates its two horizontal directions -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {i j : Port E} {A : List (Port E)} {z : Plane} {x : F}
    {L : List (Record E F)}
    {t : ℝ} {P Q : Plane} {C U W : Set Sphere}

open Metric

def offset (t : ℝ) (P Q z : Plane) :=
  z 0 - t - (max (z 1 / P 1) 0 * (P 0 - t) + max (z 1 / Q 1) 0 * (Q 0 - t))

lemma offset_cont (t : ℝ) (P Q : Plane) : Continuous (offset t P Q) := by
  unfold offset
  fun_prop

@[simp] lemma offset_axis (t x : ℝ) (P Q : Plane) :
    offset t P Q (point x 0) = x - t := by simp [offset]

lemma join_port (h : P 1 ≠ 0) (m : z 1 / P 1 ∈ Icc (0 : ℝ) 1)
    (eq : z 0 - t = z 1 / P 1 * (P 0 - t)) :
    z ∈ seg (point t 0) P := by
  rw [seg,segment_eq_image_lineMap]
  refine ⟨z 1 / P 1,m,?_⟩
  rw [AffineMap.lineMap_apply_module]
  ext i
  fin_cases i
  · simp
    linarith
  simp [div_mul_cancel₀ _ h]

lemma hit_port (hP : 0 < P 1) (hQ : Q 1 < 0) (l : Q 1 < z 1) (r : z 1 < P 1)
    (e : offset t P Q z = 0) : z ∈ seg (point t 0) P ∪ seg (point t 0) Q := by
  unfold offset at e
  rcases le_total 0 (z 1) with h|h
  · have hp := div_nonneg h hP.le
    have hq := div_nonpos_of_nonneg_of_nonpos h hQ.le
    rw [max_eq_left hp,max_eq_right hq,zero_mul,add_zero] at e
    exact .inl (join_port hP.ne' ⟨hp,(div_le_one hP).mpr r.le⟩ (sub_eq_zero.mp e))
  have hp := div_nonpos_of_nonpos_of_nonneg h hP.le
  have hq := div_nonneg_of_nonpos h hQ.le
  rw [max_eq_left hq,max_eq_right hp,zero_mul,zero_add] at e
  exact .inr (join_port hQ.ne ⟨hq,(div_le_one_of_neg hQ).mpr l.le⟩ (sub_eq_zero.mp e))

def horizontal (x : ℝ) : Sphere := OnePoint.some (point x 0)

lemma horizontal_cont : Continuous horizontal := by
  apply OnePoint.continuous_coe.comp
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  exact continuous_const

lemma opposite (hC : Jordan C) (reg : Region Cᶜ U) (hP : 0 < P 1) (hQ : Q 1 < 0)
    (h : OnePoint.some '' (seg (point t 0) P ∪ seg (point t 0) Q) ⊆ C)
    (hl : ∀ d : ℝ, 0 < d → d < 1/2 → horizontal (t-d) ∈ U)
    (hr : ∀ d : ℝ, 0 < d → d < 1/2 → horizontal (t+d) ∈ U) : False := by
  let B := {z : Plane | Q 1 < z 1 ∧ z 1 < P 1}
  have he : IsOpen B := (isOpen_lt continuous_const (by fun_prop : Continuous fun z : Plane ↦ z 1)).inter
    (isOpen_lt (by fun_prop : Continuous fun z : Plane ↦ z 1) continuous_const)
  obtain ⟨D,op,m,s,pre⟩ := hC.near reg (h ⟨point t 0,.inl (left_mem_segment ..),rfl⟩)
    (OnePoint.isOpen_image_coe.mpr he) ⟨_,⟨hQ,hP⟩,rfl⟩
  obtain ⟨r,pr,inD⟩ := Metric.isOpen_iff.mp (op.preimage horizontal_cont) t m
  obtain ⟨d,pd,small⟩ := exists_between (lt_min pr (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨dr,ds⟩ := lt_min_iff.mp small
  have cov : D ∩ U ⊆ OnePoint.some '' {z | offset t P Q z < 0} ∪
      OnePoint.some '' {z | 0 < offset t P Q z} := by
    rintro z ⟨m,n⟩
    obtain ⟨w,⟨l,r⟩,rfl⟩ := s m
    rcases lt_trichotomy (offset t P Q w) 0 with e|e|e
    · exact .inl ⟨w,e,rfl⟩
    · exact (reg.2.1 n (h ⟨_,hit_port hP hQ l r e,rfl⟩)).elim
    exact .inr ⟨w,e,rfl⟩
  have left : horizontal (t-d) ∈ D := inD (by
    rw [mem_ball,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos pd]
    exact dr)
  have right : horizontal (t+d) ∈ D := inD (by simpa [mem_ball,Real.dist_eq,abs_of_pos pd] using dr)
  obtain ⟨_,_,⟨z,l,rfl⟩,k⟩ := pre _ _
    (OnePoint.isOpen_image_coe.mpr (isOpen_lt (offset_cont t P Q) continuous_const))
    (OnePoint.isOpen_image_coe.mpr (isOpen_lt continuous_const (offset_cont t P Q))) cov
    ⟨_,⟨left,hl d pd ds⟩,point (t-d) 0,by simp [pd],rfl⟩
    ⟨_,⟨right,hr d pd ds⟩,point (t+d) 0,by simp [pd],rfl⟩
  exact (show offset t P Q z < 0 from l).not_gt (OnePoint.coe_injective.mem_set_image.mp k)

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
