import TrimodularIP.Linkage.UniversalTurn

/-! # Transport of a universal-hit lift to the shifted chart -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


variable {ι' κ' : Type} [Fintype ι'] [Fintype κ] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'}
  {s : SitesMap D F D' F' (thirdStep r) I I'}


theorem shifted_positive (h : LocalData D F γ I) (hi : i ∈ I) (hx : x ∈ Lifts D I i)
    (hu : Universal D I (centered F k) i) (hr : PositionRay D r) (hk : realVec r ∈ kernel D I)
    (he : centered F k (realVec r) = -1)
    (hy : s.L y = x + thirdStep r) : 0 ≤ realMat D' *ᵥ y := by
  have hx' : 0 ≤ realMat D *ᵥ x := by
    obtain ⟨_,hr,rfl⟩ := hx
    exact hr.1.nonneg
  intro j
  change 0 ≤ (realMat D' *ᵥ y) j
  obtain ⟨⟨a|a,b⟩,hb⟩ := s.forward (.inl j,false)
  · have hz := hb 0
    have hw := hb y
    have hle' : 0 ≤ (realMat D *ᵥ x) a := hx' a
    have hl := position_bit h.rows hr a
    simp only [position_apply] at hl
    cases b <;>
      norm_num [slack_atom,hy,thirdStep,mulVec_add,mulVec_smul] at hz hw <;>
      rcases hl with e|e <;> linarith
  have hz := hb 0
  have hw := hb y
  have hh := abs_le.mp (h.rows.loose_le hr a)
  cases b <;> norm_num [slack_atom,hy,thirdStep,mulVec_add,mulVec_smul] at hz hw
  · have h₁ : centered F a (realVec r) = 1 := by
      change -(F *ᵥ realVec r) a = _
      linarith
    have h₂ := universal_miss h hi hx hu hr hk he h₁
    change -(F *ᵥ x) a = _ at h₂
    linarith
  linarith

theorem shifted_lift (h : LocalData D F γ I) (h' : LocalData D' F' γ' I')
    (i : I) (hx : x ∈ Lifts D I i.val) (hu : Universal D I (centered F k) i.val)
    (hr : PositionRay D r) (hk : realVec r ∈ kernel D I)
    (he : centered F k (realVec r) = -1) (hl : centered F l (realVec r) = 1)
    (hy : s.L y = x + thirdStep r) : y ∈ Lifts D' I' (s.e i).val := by
  have hm (j : I) : position D' (s.e j).val y = if j.val = i.val then 1 else 0 := by
    rw [position_apply,s.coordinate,hy,thirdStep,mulVec_add,mulVec_smul,Pi.add_apply,
      Pi.smul_apply,mem_kernel.mp hk j.val j.property,smul_zero,add_zero]
    exact on_site h hx j.property
  have hf : y ∈ fiber D' I' {(s.e i).val} := by
    refine ⟨shifted_positive h i.property hx hu hr hk he hy,fun j hj ↦ ?_⟩
    obtain ⟨b,hb⟩ := s.e.surjective (⟨j,hj⟩ : I')
    have he' := hm b
    rw [hb] at he'
    change position D' j y = _
    rw [he']
    have hj' : j = (s.e b).val := congrArg Subtype.val hb.symm
    simp [bit,hj']
  apply Pivot.lift h' (s.e i).property _ hf
  refine ⟨by simpa using hm i,fun z hz hzi ↦ ?_⟩
  have ht := (universal_turn h i.property hx hu hr hk he).incident h i.property hx (fun _ he ↦ he)
  obtain ⟨a,ha⟩ := ht.line (s.L z) ((s.coordinate z i).symm.trans hzi) (by
    intro j hj hj'
    obtain ⟨b,hb⟩ := (s.shift_position j).1 hj'
    rw [← hb]
    apply hz
    simp [hb,hy,thirdStep,hj,hj'])
  obtain ⟨b,hb⟩ := (s.shift_centered l).1 hl
  have hz' := hz b (by
    rw [hb,hy,thirdStep,map_add,map_smul,hl,universal_miss h i.property hx hu hr hk he hl]
    norm_num)
  rw [hb,ha,map_smul,hl,smul_eq_mul,mul_one,neg_eq_zero] at hz'
  exact s.L.injective (by rw [ha,hz',zero_smul,map_zero])

end GroupOptimization.TrimodularIP.Linkage
