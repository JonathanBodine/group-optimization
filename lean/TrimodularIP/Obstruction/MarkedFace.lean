import TrimodularIP.Obstruction.Box

/-! # The face cut out by a single universal hit -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

structure Witness (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (p : ι) (k : κ) (w : ι → ℝ) : Prop where
  nonneg : 0 ≤ w
  universal : Universal D I (centered F k) p
  value : ∀ x, w ⬝ᵥ (realMat D *ᵥ x) =
    centered F k x - position D p x + wt D I x / 3

theorem witness (h : LocalData D F γ I) (hp : p ∈ I) (hn : NoTwo D I)
    (hh : Hit h {p}) : ∃ k w, Witness D F I p k w := by
  obtain ⟨k,hf,hu⟩ := hit_single h hh
  have hd := dominate_small h hn hf (singleton_subset_iff.mpr hp) hu (by simp)
    (fun he ↦ by simpa using he.1)
  let P := centered F k - position D p + (1/3:ℝ) • wt D I
  obtain ⟨a,ha⟩ := pull_form h P
  have he (x) : a ⬝ᵥ (realMat D *ᵥ x) = centered F k x - position D p x + wt D I x / 3 := by
    rw [ha]
    simp [P];ring
  have hv (z) (hz : z ∈ columns D) (hn : 0 ≤ z) : 0 ≤ row a z := by
    obtain ⟨y,rfl⟩ := hz
    have ht := hd y hn
    rw [score,sum_singleton] at ht
    change 0 ≤ a ⬝ᵥ (realMat D *ᵥ y)
    rw [he,position_apply,wt_eval]
    linarith
  obtain ⟨w,hwn,hw⟩ := nonneg_dual (row a) hv
  exact ⟨k,w,hwn,hu p (by simp),fun x ↦
    (hw _ (show realMat D *ᵥ x ∈ columns D from ⟨x,rfl⟩)).trans (he x)⟩

namespace Witness

variable (W : Witness D F I p k w)
include W

omit [Fintype κ] in
theorem tight (hy : 0 ≤ realMat D *ᵥ y) (hh : centered F k y ≤ position D p y - wt D I y / 3)
    (ha : w a ≠ 0) : position D a y = 0 := by
  have hle := single_le_sum (f := fun j ↦ w j * (realMat D *ᵥ y) j)
    (fun j _ ↦ mul_nonneg (W.nonneg j) (hy j)) (mem_univ a)
  have hz : w ⬝ᵥ (realMat D *ᵥ y) ≤ 0 := by rw [W.value];linarith
  exact (mul_eq_zero.mp (le_antisymm (hle.trans hz)
    (mul_nonneg (W.nonneg _) (hy _)))).resolve_left ha

omit [Fintype κ] in
theorem at_lift (h : LocalData D F γ I) (hp : p ∈ I) (hx : x ∈ Lifts D I p)
    (ha : w a ≠ 0) : position D a x = 0 := by
  obtain ⟨r,hr,rfl⟩ := hx
  refine W.tight hr.1.nonneg ?_ ha
  rw [W.universal _ hr,position_apply,(lift_mem h hr).2 _ hp,wt_int,Projection.height h hr.1,hr.2]
  norm_num [bit]

omit [Fintype κ] in
theorem at_mid (hp : p ∈ I) (hi : i ∈ I) (hj : j ∈ I) (hpi : p ≠ i) (hpj : p ≠ j)
    (hy : InQ3 D F y) (ho : Over D I y (mid p i j)) (ha : w a ≠ 0) : position D a y = 0 := by
  refine W.tight (fun i ↦ (hy.1 i).1) ?_ ha
  rw [position_apply,ho p hp,mid_value,wt_eval,sum_congr rfl ho,mid,
    spread_sum hi hj (singleton_subset_iff.mpr hp)]
  change -(F *ᵥ y) k ≤ _
  norm_num [hpi,hpj]
  linarith [hy.2 k]

end Witness

def active (I L : Finset ι) (w : ι → ℝ) : Set ι :=
  {j | (j ∈ I → j ∈ L) ∧ w j = 0}

def tangentBox (D : Matrix ι (Fin n) ℤ) (I L : Finset ι)
    (w : ι → ℝ) (x : Fin n → ℝ) := inside (columns (flips D x)) (active I L w)

omit [Fintype κ] in
theorem tangentBox_unit (hm : MassRows D F γ) (I L : Finset ι) (w : ι → ℝ) (x : Fin n → ℝ) :
    UnitSpace (tangentBox D I L w x) :=
  unit_inside (UnitSpace.of_columns (flips_unit hm x)) _
end GroupOptimization.TrimodularIP.Obstruction
