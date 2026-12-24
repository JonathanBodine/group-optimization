import TrimodularIP.Linkage.FiberPrices

/-! # Binary dual coefficients for a free centered row -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {b a : ι → ℝ} {k : κ}

def score (I W : Finset ι) (a : ι → ℝ) := (∑ i ∈ W, a i) - (∑ i ∈ I, a i) / 3

def Dominant (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n) (W : Finset ι) :=
  ∀ x, 0 ≤ realMat D *ᵥ x → score I W (realMat D *ᵥ x) ≤ P x

omit [Fintype ι] in
theorem score_over (ho : Over D I x a) (hs : S ⊆ I) :
    score I S (realMat D *ᵥ x) = score I S a := by
  unfold score
  rw [sum_congr rfl (fun i hi ↦ ho i (hs hi)),sum_congr rfl ho]

omit [Fintype ι] in
theorem sum_over (X : ι → Fin n → ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, position D j (X i) = if j = i then 1 else 0)
    (a : ι → ℝ) : Over D I (∑ i ∈ I, a i • X i) a := by
  intro j hj
  change position D j _ = _
  rw [map_sum,sum_eq_single_of_mem j hj]
  · simp [h _ hj _ hj]
  intro i hi hne
  simp [h i hi j hj,Ne.symm hne]

theorem over_exists (h : LocalData D F γ I) (ha : ∀ i ∈ I, 0 ≤ a i) :
    ∃ x, 0 ≤ realMat D *ᵥ x ∧ Over D I x a := by
  let X := fun i ↦ if hi : i ∈ I then realVec (Projection.lift h ⟨i,hi⟩) else 0
  refine ⟨_,?_,sum_over X ?_ a⟩
  · intro j
    rw [mulVec_sum,Finset.sum_apply]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    apply mul_nonneg (ha i hi)
    rw [show X i = _ from dite_eq_left hi]
    exact (unit_eval h ⟨i,hi⟩).1.nonneg j
  intro i hi j hj
  rw [show X i = _ from dite_eq_left hi]
  exact (unit_eval h ⟨i,hi⟩).2 j hj

theorem SiteBasis.split (h : LocalData D F γ I) (hb : SiteBasis D I b)
    (he : ∀ z ∈ kernel D I, b ⬝ᵥ (realMat D *ᵥ z) = centered F k z) :
    ∃ W ⊆ I, ∀ x, centered F k x =
      b ⬝ᵥ (realMat D *ᵥ x) + score I W (realMat D *ᵥ x) := by
  choose! r hr hr' hzero using fun i (hi : i ∈ I) ↦ hb.isolate h hi
  let P := centered F k
  let X := fun i ↦ realVec (r i)
  have hu (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      position D j (X i) = if j = i then 1 else 0 := by
    unfold X
    rw [position_apply,← realVec_mulVec,realVec_apply,hr' i hi j hj]
    simp
  have hl (i) (hi : i ∈ I) : P (X i) = 2/3 ∨ P (X i) = -1/3 := by
    have hbd : |P (X i)| ≤ 1 := by
      change |-(F *ᵥ realVec (r i)) k| ≤ 1
      rw [abs_neg]
      exact signed_circuit_row h.rows.identityRows h.rows.tu h.rows.rounding.minor (hr i hi) k
    obtain ⟨z,hz⟩ := center_residue h k (r i)
    have hs : (∑ j ∈ I, ((D *ᵥ r i) j : ℝ)) = 1 := by
      rw [sum_eq_single_of_mem i hi]
      · simp [hr' i hi i hi]
      intro j hj hne
      simp [hr' i hi j hj,hne]
    rw [hs] at hz
    change P (X i) = _ at hz
    have h₁ : (-2:ℤ) < z := by exact_mod_cast (show (-2:ℝ) < (z:ℝ) by linarith [abs_le.mp hbd])
    have h₂ : z < 1 := by exact_mod_cast (show (z:ℝ) < 1 by linarith [abs_le.mp hbd])
    rcases (show z = -1 ∨ z = 0 by omega) with he|he <;> rw [he] at hz <;>
      norm_num at hz <;> first | left;linarith | right;linarith
  refine ⟨I.filter (fun i ↦ P (X i) = 2/3),filter_subset _ _,fun x ↦ ?_⟩
  let a := realMat D *ᵥ x
  let y := ∑ i ∈ I, a i • X i
  have hm : x - y ∈ kernel D I := by
    apply mem_kernel.mpr
    intro i hi
    rw [mulVec_sub,Pi.sub_apply,sum_over X hu a i hi,sub_self]
  have hz : b ⬝ᵥ (realMat D *ᵥ y) = 0 := by
    unfold y
    rw [mulVec_sum,dotProduct_sum]
    exact sum_eq_zero fun i hi ↦ by simp [X,mulVec_smul,dotProduct_smul,hzero i hi]
  have hy : P y = score I (I.filter fun i ↦ P (X i) = 2/3) a := by
    unfold score y
    rw [map_sum,sum_filter,Finset.sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [map_smul,smul_eq_mul]
    rcases hl i hi with e|e <;> rw [e] <;> norm_num <;> ring
  have eq := he _ hm
  rw [mulVec_sub,dotProduct_sub,hz,sub_zero,map_sub,hy] at eq
  exact (sub_eq_iff_eq_add.mp eq.symm)

end GroupOptimization.TrimodularIP.Linkage
