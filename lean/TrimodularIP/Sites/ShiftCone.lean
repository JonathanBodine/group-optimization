import TrimodularIP.Sites.ShiftSets

/-! # The cone modulo the displacement of a new origin -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

theorem small_slab (F : Matrix κ (Fin n) ℝ) (hx : 0 ≤ realMat D *ᵥ x) :
    ∃ t : ℝ, 0 < t ∧ InQ3 D F (t⁻¹ • x) := by
  let z := stacked D F *ᵥ x
  let m := ∑ i, |z i|
  have hm : 0 ≤ m := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hb (i) : |z i| ≤ m := single_le_sum (f := fun j ↦ |z j|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  let t := 3 * (m+1)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,fun i ↦ ?_,fun j ↦ ?_⟩
  · rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    refine ⟨mul_nonneg (inv_pos.mpr ht).le (hx i), (inv_mul_le_iff₀ ht).mpr ?_⟩
    have he : |(realMat D *ᵥ x) i| ≤ m := hb (.inl i)
    unfold t
    linarith [(abs_le.mp he).2]
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
  have he : |(F *ᵥ x) j| ≤ m := hb (.inr j)
  refine ⟨(le_inv_mul_iff₀ ht).mpr ?_,(inv_mul_le_iff₀ ht).mpr ?_⟩ <;>
    unfold t <;> linarith [abs_le.mp he]

namespace SitesMap
variable (s : SitesMap D F D' F' v I I')
include s

theorem realize (hx : 0 ≤ realMat D *ᵥ x) :
    ∃ y, 0 ≤ realMat D' *ᵥ y ∧ ∃ t : ℝ, 0 < t ∧ s.L y = x - t • v := by
  obtain ⟨t,ht,hs⟩ := small_slab F hx
  obtain ⟨y,hy⟩ := s.onto (t⁻¹ • x)
  rw [← hy] at hs
  have hn : 0 ≤ realMat D' *ᵥ y := fun i ↦ (((s.box y).mpr hs).1 i).1
  refine ⟨t • y,by rw [mulVec_smul];exact smul_nonneg ht.le hn,t,ht,?_⟩
  have he : s.L y = t⁻¹ • x - v := by rw [← hy,Change.point];abel
  rw [map_smul,he,smul_sub,smul_inv_smul₀ ht.ne']

theorem reverse_realize (hx : 0 ≤ realMat D' *ᵥ x) :
    ∃ y, 0 ≤ realMat D *ᵥ y ∧ ∃ t : ℝ, 0 < t ∧ y = s.L x + t • v := by
  obtain ⟨y,hy,t,ht,he⟩ := s.inverse.realize hx
  change s.L.symm y = x - t • -(s.L.symm v) at he
  refine ⟨y,hy,t,ht,?_⟩
  apply s.L.symm.injective
  rw [he,map_add,map_smul,s.L.symm_apply_apply,smul_neg,sub_neg_eq_add]

theorem coordinate (x : Fin n → ℝ) (i : I) :
    (realMat D' *ᵥ x) (s.e i).val = (realMat D *ᵥ s.L x) i.val := by
  have hz := s.site 0 i
  rw [s.origin,mulVec_zero] at hz
  rw [s.site,Change.point,mulVec_add,Pi.add_apply,← hz,Pi.zero_apply,zero_add]

variable {S' : Finset ι'} {P' : Form n}
omit s in
theorem Correspond.values {s : SitesMap D F D' F' v I I'}
    (hc : s.Correspond S S') (hv : P v = 0) (he : ∀ z, P' z = P (s.L z))
    (a : ℝ) :
    (∀ y ∈ fiber D I S, a ≤ P y) ↔ (∀ y ∈ fiber D' I' S', a ≤ P' y) := by
  have hz (i : I) : (realMat D *ᵥ v) i.val = 0 := by
    rw [← s.origin,← s.site,mulVec_zero]
    rfl
  have hb (i : I) : bit S' (s.e i).val = bit S i.val := by simp [bit,hc.2.2]
  constructor
  · intro ha y hy
    obtain ⟨x,hx,t,_,rfl⟩ := s.reverse_realize hy.1
    have hf : s.L y + t • v ∈ fiber D I S := by
      refine ⟨hx,fun i hi ↦ ?_⟩
      let j : I := ⟨i,hi⟩
      rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,hz j,smul_zero,add_zero,
        ← s.coordinate y j,hy.2 _ (s.e j).property,hb]
    have hh := ha _ hf
    rw [map_add,map_smul,hv,smul_zero,add_zero,← he] at hh
    exact hh
  intro ha x hx
  obtain ⟨y,hy,t,_,eq⟩ := s.realize hx.1
  have hf : y ∈ fiber D' I' S' := by
    refine ⟨hy,fun i hi ↦ ?_⟩
    obtain ⟨j,hj⟩ := s.e.surjective ⟨i,hi⟩
    have hr := s.coordinate y j
    rw [eq,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,hz j,smul_zero,sub_zero,
      hx.2 _ j.property,← hb,hj] at hr
    exact hr
  have hh := ha _ hf
  rw [he,eq,map_sub,map_smul,hv,smul_zero,sub_zero] at hh
  exact hh

theorem free (hv : P v = 0) (he : ∀ z, P' z = P (s.L z)) :
    Free D I P ↔ Free D' I' P' := (Correspond.empty s).values hv he 0

theorem lower (hv : P v = 0) (he : ∀ z, P' z = P (s.L z)) (i : I) (a : ℝ) :
    Lower D I P i.val a ↔ Lower D' I' P' (s.e i).val a := (Correspond.single s i).values hv he a

end SitesMap

end Projection
end GroupOptimization.TrimodularIP.Sites
