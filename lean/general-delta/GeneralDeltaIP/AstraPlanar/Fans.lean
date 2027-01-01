import GeneralDeltaIP.AstraPlanar.Lattice

/-! # Ordered fans between parallel levels -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Set
variable {a b c z : Point} {U T : Set Point}

variable {x y u v s t : ℝ}

def fan (x y : ℝ) := span (x,0) (y,1)

theorem fan_track (x y : ℝ) : Track (x,0) (y,1) (fan x y) :=
  span_track (by simp)

theorem fan_iff : z ∈ fan x y ↔ 0 < z.2 ∧ z.2 < 1 ∧ z.1 = between x y z.2 := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    simpa [blend,between] using ht
  rintro ⟨a,b,c⟩
  exact ⟨z.2,⟨a,b⟩,Prod.ext c.symm (by simp [blend,between])⟩

theorem fan_order (h : z ∈ fan x y) (g : z ∈ fan u v) (xu : x ≤ u) (yv : y ≤ v) :
    x = u ∧ y = v := by
  obtain ⟨lo,hi,e⟩ := fan_iff.mp h
  have eq := e.symm.trans (fan_iff.mp g).2.2
  unfold between at eq
  constructor
  · by_contra ne
    nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne xu ne)) (sub_pos.mpr hi),
      mul_nonneg (sub_nonneg.mpr yv) lo.le]
  · by_contra ne
    nlinarith [mul_nonneg (sub_nonneg.mpr xu) (sub_nonneg.mpr hi.le),
      mul_pos (sub_pos.mpr (lt_of_le_of_ne yv ne)) lo]

theorem fan_unique {ι : Type} [LinearOrder ι] {X Y : ι → ℝ}
    (hx : Monotone X) (hy : Monotone Y) (inj : ∀ i j, X i = X j → Y i = Y j → i = j)
    {i j : ι} (a : z ∈ fan (X i) (Y i)) (b : z ∈ fan (X j) (Y j)) : i = j := by
  rcases le_total i j with h|h
  · exact (fan_order a b (hx h) (hy h)).elim (inj i j)
  exact ((fan_order b a (hx h) (hy h)).elim (inj j i)).symm

def stair (R : ℝ) (i : Fin 3) : ℝ := ![-R,0,R] i

theorem stair_mono {R : ℝ} (h : 0 < R) : StrictMono (stair R) := by
  intro i j ij
  fin_cases i <;> fin_cases j <;> first | exact (by contradiction) | (norm_num [stair] at ij ⊢; linarith)

theorem stair_between {R : ℝ} (h : 0 < R) (i) : -R ≤ stair R i ∧ stair R i ≤ R := by
  fin_cases i <;> simp [stair] <;> linarith

theorem fan_between (a : z ∈ fan x y) (hx : -s ≤ x ∧ x ≤ s) (hy : -s < y ∧ y < s) :
    -s < z.1 ∧ z.1 < s := by
  obtain ⟨b,c,e⟩ := fan_iff.mp a
  unfold between at e
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr c.le),
      mul_pos b (sub_pos.mpr hy.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr c.le),
      mul_pos b (sub_pos.mpr hy.2)]

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
