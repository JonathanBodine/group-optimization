import Mathlib
import GroupOptimization.Circuits.Decomposition
import TrimodularIP.Representatives.Duality

/-!
# TU boxes and positive functionals

The TU arguments in §5 and Appendix A use the rationality of the subspace
and the unit bound on primitive circuits. We state these conditions separately
from a choice of equations. This permits restrictions to coordinate faces.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Matrix Finset Module

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

/-- The two consequences of total unimodularity needed for box rounding. -/
structure UnitSpace (V : Submodule ℝ (ι → ℝ)) : Prop where
  stable : Stable V
  unit : ∀ q, Circuit V q → ∀ i, |q i| ≤ 1

/-- The Farkas step of Lemma 5.3. A functional nonnegative on the
nonnegative part of the subspace admits a nonnegative coordinate row. -/
theorem nonneg_dual (h : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hn : ∀ w ∈ V, 0 ≤ w → 0 ≤ h w) :
    ∃ a : ι → ℝ, 0 ≤ a ∧ ∀ w ∈ V, a ⬝ᵥ w = h w := by
  obtain ⟨_, a, _, ha, hd, _⟩ :=
    finiteLPDuality (-V.subtype) 0 (-h.comp V.subtype)
      ⟨0, by simp⟩ ⟨0, fun w hw ↦ neg_nonpos.mpr (hn w.val w.property (neg_nonpos.mp hw))⟩
  refine ⟨a, ha, fun w hw ↦ ?_⟩
  have e : a ⬝ᵥ (-w) = -(h w) := hd ⟨w, hw⟩
  rwa [dotProduct_neg, neg_inj] at e

namespace UnitSpace

theorem on_slice (h : UnitSpace V) (i : ι) : UnitSpace (slice V i) :=
  ⟨h.stable.slice_stable i, fun q hq ↦ h.unit q hq.of_slice⟩

/-- Choose a primitive step whose sign does not decrease the objective. -/
theorem direction (h : UnitSpace V) {x : ι → ℝ} (hx : x ∈ V) (hne : x ≠ 0)
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ q, Circuit V q ∧ 0 ≤ f (realVec q) := by
  obtain ⟨t, _, _, hq, _⟩ := peel h.stable hx hne
  rcases le_total 0 (f (realVec t.dir)) with hp | hp
  · exact ⟨_, hq, hp⟩
  refine ⟨_, hq.neg, ?_⟩
  rw [show realVec (-t.dir) = -realVec t.dir by ext; simp, map_neg]
  exact neg_nonneg.mpr hp

/-- Follow a ternary direction to the first wall. The hitting coordinate
can be cleared by subtracting an integral multiple of the direction. -/
theorem hit_wall (h : UnitSpace V) {q : ι → ℤ} (hq : Circuit V q)
    {x : ι → ℝ} {l u : ι → ℤ} (hl : realVec l ≤ x) (hu : x ≤ realVec u) :
    ∃ (i : ι) (t : ℝ) (a : ℤ), q i ≠ 0 ∧ 0 ≤ t ∧
      realVec l ≤ x + t • realVec q ∧ x + t • realVec q ≤ realVec u ∧
      (x + t • realVec q) i = (a : ℝ) * (q i : ℝ) := by
  classical
  let s := univ.filter fun i ↦ q i ≠ 0
  let d (i : ι) : ℝ := if q i = 1 then u i - x i else x i - l i
  have hn : s.Nonempty := by
    obtain ⟨j, hj⟩ := exists_coord hq.elementary.ne
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, by simpa using hj⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image s d hn
  have hi' := (mem_filter.mp hi).2
  have ht : 0 ≤ d i := by
    unfold d
    split
    · exact sub_nonneg.mpr (hu i)
    · exact sub_nonneg.mpr (hl i)
  have bounds (j : ι) : (l j : ℝ) ≤ (x + d i • realVec q) j ∧
      (x + d i • realVec q) j ≤ u j := by
    have hu' : x j ≤ (u j : ℝ) := hu j
    have hl' : (l j : ℝ) ≤ x j := hl j
    have hq' := abs_le.mp (h.unit _ hq j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realVec_apply]
    by_cases hj : q j = 0
    · simpa [hj] using And.intro hl' hu'
    have hd := hmin j (mem_filter.mpr ⟨mem_univ j, hj⟩)
    rcases (show q j = 1 ∨ q j = -1 by omega) with e | e
    · rw [show d j = u j - x j by simp [d, e]] at hd
      simp only [e, Int.cast_one, mul_one]
      constructor <;> linarith
    · rw [show d j = x j - l j by simp [d, e]] at hd
      simp only [e, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      constructor <;> linarith
  refine ⟨i, d i, if q i = 1 then u i else -l i, hi', ht,
    fun j ↦ (bounds j).1, fun j ↦ (bounds j).2, ?_⟩
  have hq' := abs_le.mp (h.unit _ hq i)
  rcases (show q i = 1 ∨ q i = -1 by omega) with e | e <;> simp [d, e]

/-- Every point in an integral box admits a lattice point in the same
box with at least as large a value of any prescribed linear objective.
After hitting a wall we translate the wall to zero by a circuit and recurse
in one lower dimension. No full-dimensionality assumption is needed. -/
theorem round_box {V : Submodule ℝ (ι → ℝ)} (h : UnitSpace V) {x : ι → ℝ} (hx : x ∈ V)
    {l u : ι → ℤ} (hl : realVec l ≤ x) (hu : x ≤ realVec u)
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ z : ι → ℤ, realVec z ∈ V ∧ l ≤ z ∧ z ≤ u ∧ f x ≤ f (realVec z) := by
  by_cases h0 : x = 0
  · subst x
    refine ⟨0, by simp, fun i ↦ ?_, fun i ↦ ?_, by simp⟩
    · simpa using hl i
    · simpa using hu i
  obtain ⟨q, hq, hf⟩ := h.direction hx h0 f
  obtain ⟨i, t, a, hi, ht, hb, hc, he⟩ := h.hit_wall hq hl hu
  let b := a • q
  let y := x + t • realVec q
  have eq : realVec b = (a : ℝ) • realVec q := by
    ext j
    simp [b]
  have hbV : realVec b ∈ V := eq.symm ▸ V.smul_mem _ hq.elementary.mem
  have hy : y - realVec b ∈ slice V i := by
    refine mem_slice.mpr ⟨V.sub_mem (V.add_mem hx (V.smul_mem _ hq.elementary.mem)) hbV, ?_⟩
    rw [Pi.sub_apply, eq, Pi.smul_apply, smul_eq_mul, realVec_apply]
    exact sub_eq_zero.mpr he
  have hlow : realVec (l - b) ≤ y - realVec b := by
    rw [show realVec (l - b) = realVec l - realVec b by ext; simp]
    exact sub_le_sub hb le_rfl
  have hupp : y - realVec b ≤ realVec (u - b) := by
    rw [show realVec (u - b) = realVec u - realVec b by ext; simp]
    exact sub_le_sub hc le_rfl
  have dim := slice_lt hq.elementary.mem (i := i) (by simpa using hi)
  obtain ⟨w, hw, hwl, hwu, hwf⟩ := (h.on_slice i).round_box hy hlow hupp f
  have hw' := (mem_slice.mp hw).1
  have hsum : realVec (w + b) = realVec w + realVec b := by ext; simp
  refine ⟨w + b, hsum.symm ▸ V.add_mem hw' hbV, sub_le_iff_le_add.mp hwl,
    le_sub_iff_add_le.mp hwu, ?_⟩
  rw [hsum, map_add]
  rw [map_sub, sub_le_iff_le_add] at hwf
  exact le_trans (by
    unfold y
    rw [map_add, map_smul, smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht hf)) hwf
termination_by finrank ℝ V
decreasing_by exact Submodule.finrank_lt_finrank_of_lt dim

/-- In particular one can round each coordinate to its floor or ceiling
simultaneously, while staying in the subspace and preserving an objective. -/
theorem round (h : UnitSpace V) {x : ι → ℝ} (hx : x ∈ V)
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ z : ι → ℤ, realVec z ∈ V ∧ (∀ i, ⌊x i⌋ ≤ z i ∧ z i ≤ ⌈x i⌉) ∧
      f x ≤ f (realVec z) := by
  obtain ⟨z, hz, hl, hu, hf⟩ := h.round_box hx
    (l := fun i ↦ ⌊x i⌋) (u := fun i ↦ ⌈x i⌉)
    (fun _ ↦ Int.floor_le _) (fun _ ↦ Int.le_ceil _) f
  exact ⟨z, hz, fun i ↦ ⟨hl i, hu i⟩, hf⟩

end UnitSpace
end GroupOptimization.TrimodularIP.Sites
