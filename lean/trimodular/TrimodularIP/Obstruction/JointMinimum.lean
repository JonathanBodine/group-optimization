import TrimodularIP.Obstruction.Empty

/-! # A common selection from equality at a projected midpoint -/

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

omit [Fintype κ] in
theorem cone_lower (h : LocalData D F γ I) (hs : S ⊆ I) (hn : NoMulti D I S)
    (hf : Free D I P) (hl : ∀ i ∈ S, Lower D I P i (w i))
    (hy : 0 ≤ realMat D *ᵥ y) (hz : ∀ i ∈ I, i ∉ S → position D i y = 0) :
    charge D S w y ≤ P y := by
  obtain ⟨m,r,c,_,hr,he⟩ := decomposePositionReal h.rows.rounding hy
  have hsub (j) : footprint D I (r j) ⊆ S := by
    intro i hi
    have ht := (mem_footprint.mp hi).1
    by_contra hh
    have h₁ := hz i ht hh
    rw [← he,map_sum] at h₁
    have h₂ := single_le_sum (f := fun a ↦ position D i (c a • realVec (r a)))
      (fun a _ ↦ by rw [map_smul,smul_eq_mul]; exact mul_nonneg (hr a).2.le ((hr a).1.nonneg i))
      (mem_univ j)
    rw [map_smul,smul_eq_mul,position_apply,reading_bit h (hr j).1 ht,bit,ite_eq_left hi,
        mul_one] at h₂
    exact (hr j).2.not_ge (h₂.trans_eq h₁)
  rw [← he,map_sum,map_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,charge_ray h hs (hr j).1 (hsub j)]
  apply mul_le_mul_of_nonneg_left _ (hr j).2.le
  rcases classify_ray hn (hr j).1 (hsub j) with h₀|⟨i,hi,h₀⟩
  · rw [h₀,sum_empty]
    exact hf _ ((ray_fiber h (hr j).1 (empty_subset _)).mpr h₀)
  rw [h₀,sum_singleton]
  exact hl i hi _ (lift_mem h ⟨(hr j).1,h₀⟩)

omit [Fintype κ] in
theorem mid_lower (h : LocalData D F γ I)
    (hi : i ∈ I) (hj : j ∈ I) (hp : p ∈ I)
    (hpi : p ≠ i) (hpj : p ≠ j) (hij : i ≠ j)
    (hn : NoMulti D I {p,i,j}) (hf : Free D I P)
    {a b c : ℝ} (ha : Lower D I P p a) (hb : Lower D I P i b) (hc : Lower D I P j c)
    (hy : 0 ≤ realMat D *ᵥ y) (ho : Over D I y (mid p i j)) :
    a + b/2 + c/2 ≤ P y := by
  have hs : ({p,i,j} : Finset ι) ⊆ I :=
    insert_subset hp (insert_subset hi (singleton_subset_iff.mpr hj))
  let w (l : ι) := if l = p then a else if l = i then b else c
  have hl (l) (hl : l ∈ ({p,i,j} : Finset ι)) : Lower D I P l (w l) := by
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · simpa [w]
    · simpa [w,hpi.symm]
    simpa [w,hpj.symm,hij.symm]
  have hz (l) (hl : l ∈ I) (hno : l ∉ ({p,i,j} : Finset ι)) : position D l y = 0 := by
    simp only [mem_insert,mem_singleton,not_or] at hno
    rw [position_apply,ho l hl,mid_value]
    norm_num [hno.1,hno.2.1,hno.2.2]
  apply le_trans _ (cone_lower h hs hn hf hl hy hz)
  rw [charge_eval]
  simp [w,ho i hi,ho p hp,ho j hj,mid_value,hpi,hpj,hij,hpi.symm,hpj.symm,hij.symm]
  linarith

end GroupOptimization.TrimodularIP.Obstruction
