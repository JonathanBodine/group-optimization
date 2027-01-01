import GeneralDeltaIP.AstraDisk.CompactData
import GeneralDeltaIP.AstraDisk.Branch

/-! # Real functions with independently specified affine germs -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric
open scoped Classical

namespace Clusters

abbrev XY := ℝ × ℝ

variable {I : Type} {x : I → ℝ}

lemma falls_off [Finite I] (h : Injective x) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → 3*r ≤ |x i-x j| := by
  have w : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → 3*r ≤ |x i-x j| := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ n ↦ (n e).elim
    have t : Continuous (fun r : ℝ ↦ 3*r) := by fun_prop
    have pos := abs_pos.mpr (sub_ne_zero.mpr (h.ne e))
    have k := t.continuousAt.eventually (gt_mem_nhds
      (show 3*(0:ℝ) < |x i - x j| from by simpa using pos))
    exact k.mono fun _ h _ ↦ le_of_lt h
  obtain ⟨r,p,m⟩ := ((eventually_mem_nhdsWithin.and (w.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)))).exists)
  exact ⟨r,p,m⟩

lemma affineGerms [Finite I] (h : Injective x) (y a : I → ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ i, ∀ᶠ z in 𝓝 (x i), f z = y i + a i * (z-x i) := by
  let := Fintype.ofFinite I
  obtain ⟨r,pos,sep⟩ := falls_off h
  let w := fun (i : I) (z : ℝ) ↦ max 0 (min 1 ((2*r - |z-x i|)/r))
  let f := fun (i : I) (z : ℝ) ↦ w i z * (y i + a i * (z-x i))
  refine ⟨fun z ↦ ∑ i, f i z,?_,fun i ↦ ?_⟩
  · unfold f w
    fun_prop
  filter_upwards [ball_mem_nhds (x i) pos] with z hz
  rw [mem_ball,Real.dist_eq] at hz
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have one : w i z = 1 := by
      unfold w
      rw [min_eq_left ((le_div_iff₀ pos).mpr (by linarith)),max_eq_right zero_le_one]
    simp [f,one]
  intro j _ ne
  have zero : w j z = 0 := by
    have bound := dist_triangle (x j) z (x i)
    rw [dist_comm (x j) z,Real.dist_eq,Real.dist_eq,Real.dist_eq] at bound
    have neg : (2*r - |z - x j|)/r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [sep j i ne]) pos.le
    exact max_eq_left ((min_le_right ..).trans neg)
  simp [f,zero]

lemma existsSlope [Finite I] (x y : I → ℝ) (h : ∀ i, x i ≠ 0 ∨ y i ≠ 0) :
    ∃ a : ℝ, ∀ i, x i + a*y i ≠ 0 := by
  obtain ⟨a,off⟩ := (finite_range (fun i ↦ -x i / y i)).exists_notMem
  refine ⟨a,fun i eq ↦ ?_⟩
  by_cases e : y i = 0
  · exact ((h i).resolve_right (not_not.mpr e)) (by simpa [e] using eq)
  exact off ⟨i, (div_eq_iff e).mpr (by linarith)⟩

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
