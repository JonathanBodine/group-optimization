import TrimodularIP.Linkage.AdjacentA

/-! # Crossings represented by primitive incident directions -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


structure Crossing (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (i j : ι) (x y d : Fin n → ℝ) : Prop where
  selected : ∃ c, Generic D c ∧ Free D I c ∧ Best D I c i x ∧ Best D I c j y
  incident : Turn D I (x+y) d
  recession : 0 ≤ realMat D *ᵥ d
  first : ∃ k, centered F k x = 2/3 ∧ centered F k y = -1/3 ∧ centered F k d = -1
  second : ∃ l, centered F l y = 2/3 ∧ centered F l x = -1/3 ∧ centered F l d = -1

theorem Turn.exposed (ht : Turn D I x d) (hx : 0 ≤ realMat D *ᵥ x)
    (hd : 0 ≤ realMat D *ᵥ d) :
    Exposes D (Projection.kernel D I) x {y | ∃ t : ℝ, 0 ≤ t ∧ y = x + t • d} := by
  convert expose_zeros D (Projection.kernel D I) x (x+d) using 1
  ext y
  constructor
  · rintro ⟨t,ht',rfl⟩
    refine ⟨⟨by rw [add_sub_cancel_left];exact (Projection.kernel D I).smul_mem _ ht.kernel,
      by rw [mulVec_add,mulVec_smul];exact add_nonneg hx (smul_nonneg ht' hd)⟩,fun i hi ↦ ?_⟩
    have hx' : 0 ≤ position D i x := hx i
    have hd' : 0 ≤ position D i d := hd i
    rw [map_add] at hi
    rw [map_add,map_smul,show position D i x = 0 by linarith,
      show position D i d = 0 by linarith,smul_zero,zero_add]
  rintro ⟨hy,hb⟩
  obtain ⟨t,he⟩ := ht.line _ hy.1 fun i hi hd ↦ by
    rw [map_sub,hb _ (by simp [hi,hd]),hi,sub_zero]
  have he' := (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  obtain ⟨j,hj,hj'⟩ := ht.active
  have hpos : 0 ≤ position D j y := hy.2 j
  rw [he',map_add,map_smul,hj,hj',zero_add,smul_eq_mul,mul_one] at hpos
  exact ⟨t,hpos,he'⟩

theorem Crossing.edge (hc : Crossing D F I i j x y d) (h : LocalData D F γ I) :
    Exposes D (kernel D I) (x+y) {z | ∃ t : ℝ, 0 ≤ t ∧ z = (x+y) + t • d} ∧
      ∃ r, PositionRay D r ∧ realVec r = d ∧ footprint D I r = ∅ := by
  obtain ⟨_,_,_,hx,hy⟩ := hc.selected
  obtain ⟨a,_,ha⟩ := hc.incident.active
  obtain ⟨r,hr,he⟩ := (hc.incident.pivot ha).ray h.rows hc.recession
  refine ⟨hc.incident.exposed ?_ hc.recession,r,hr,he,(ray_fiber h hr (empty_subset _)).mp ?_⟩
  · rw [mulVec_add]
    exact add_nonneg (hx.mem h).1 (hy.mem h).1
  rw [he]
  exact ⟨hc.recession,fun i hi ↦ by rw [mem_kernel.mp hc.incident.kernel i hi];simp [bit]⟩

omit [Fintype ι] in
theorem Turn.restrict (ht : Turn D I z d) (hb : Below D x z)
    (hd : 0 ≤ realMat D *ᵥ d) : Turn D I x d := by
  obtain ⟨i,hi,hi'⟩ := ht.active
  exact ⟨ht.kernel,fun j _ ↦ hd j,⟨i,hb i hi,hi'⟩,
    fun y hy hz ↦ ht.line y hy fun j hj ↦ hz j (hb j hj)⟩

end GroupOptimization.TrimodularIP.Linkage
