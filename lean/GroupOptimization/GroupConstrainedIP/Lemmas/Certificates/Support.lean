import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Feasible

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℤ n}
  {x : Vec ℚ n}

open Finset LP

theorem bounded {β : Vec ℚ p} (h : Bornology.IsBounded {x | overQ A *ᵥ x ≤ β})
    (hx : overQ A *ᵥ x ≤ β) {d : Vec ℚ n} (hd : overQ A *ᵥ d ≤ 0) : d = 0 := by
  by_contra ne
  have pos := norm_pos_iff.mpr ne
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp h
  obtain ⟨k,hk⟩ := exists_nat_gt (C / ‖d‖)
  have f : overQ A *ᵥ (x + (k : ℚ) • d) ≤ β := by
    rw [mulVec_add,mulVec_smul]
    exact (add_le_of_nonpos_right (smul_nonpos_of_nonneg_of_nonpos (by positivity) hd)).trans hx
  have ht := hC f hx
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul] at ht
  have eq : ‖(k : ℚ)‖ = (k : ℝ) := by rw [← Rat.norm_cast_real];simp
  rw [eq] at ht
  exact (not_lt.mpr ht) ((div_lt_iff₀ pos).mp hk)

theorem dual_rank (A : Mat ℤ p n) : (overQ (dual A)).rank = p := by
  have inj : Function.Injective (overQ (dual A)).mulVec := by
    intro v w he
    ext i
    have e := congrFun he (i.castAdd (n+n))
    simpa [dual,overQ,mulVec,dotProduct,Matrix.one_apply,ite_mul] using e
  rw [Matrix.rank,LinearMap.finrank_range_of_inj (show Function.Injective
    (overQ (dual A)).mulVecLin from inj),Module.finrank_pi,Fintype.card_fin]

def supp (y : Vec ℚ p) := univ.filter fun i ↦ y i ≠ 0

@[simp] theorem mem_supp {y : Vec ℚ p} {i} : i ∈ supp y ↔ y i ≠ 0 := by simp [supp]

theorem independent {y : Vec ℚ p} (h : Vertex (dual A) (intVec ℚ (target p c)) y) :
    LinearIndepOn ℚ (overQ A).row (supp y) := by
  rw [linearIndepOn_iff]
  intro f hf he
  have zero : (overQ A)ᵀ *ᵥ (fun i ↦ f i) = 0 := by
    rw [Finsupp.linearCombination_apply,Finsupp.sum_fintype f (fun i a ↦ a • (overQ A).row i) (fun _ ↦ zero_smul _ _)] at he
    ext i
    simpa [Matrix.row,Finset.sum_apply,mul_comm,mulVec,dotProduct] using congrFun he i
  have ev := h.2 (fun i ↦ f i) (by
    intro j hj
    cases j using Fin.addCases with
    | left i =>
      have z : y i = 0 := by
        simpa [overQ,dual,target,intVec,mulVec,dotProduct,Matrix.one_apply,ite_mul] using hj
      have g := (Finsupp.mem_supported' ℚ _).mp hf i (by simp [z])
      simp [dual,overQ,mulVec,dotProduct,Matrix.one_apply,ite_mul,g]
    | right i =>
      cases i using Fin.addCases with
      | left i => simpa [overQ,dual,mulVec] using congrFun zero i
      | right i =>
        simp only [dual,overQ,mulVec,Matrix.map_apply,stack_right]
        simpa [overQ,mulVec,dotProduct] using congrFun zero i)
  ext i
  exact congrFun ev i

theorem spans {y : Vec ℚ p} :
    (overQ A)ᵀ *ᵥ y ∈ Submodule.span ℚ ((overQ A).row '' (supp y : Set (Fin p))) := by
  have eq : (overQ A)ᵀ *ᵥ y = ∑ i, y i • (overQ A).row i := by
    ext i
    simp [Matrix.row,Finset.sum_apply,mul_comm,mulVec,dotProduct]
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  by_cases h : y i = 0
  · simp [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,mem_supp.mpr h,rfl⟩)

theorem tight {y : Vec ℚ p} {β : Vec ℚ p} {v : Vec ℚ n}
    (hx : overQ A *ᵥ x ≤ β) (hy : 0 ≤ y) (he : (overQ A)ᵀ *ᵥ y = v)
    (eq : v ⬝ᵥ x = β ⬝ᵥ y) (z : Vec ℚ n) (hz : overQ A *ᵥ z ≤ β) :
    (∀ w, overQ A *ᵥ w ≤ β → v ⬝ᵥ w ≤ v ⬝ᵥ z) ↔
      ∀ i ∈ supp y, (overQ A *ᵥ z) i = β i := by
  have dot (w : Vec ℚ n) : v ⬝ᵥ w = (overQ A *ᵥ w) ⬝ᵥ y := by
    rw [← he,mulVec_transpose,← dotProduct_mulVec,dotProduct_comm]
  constructor
  · intro h i hi
    have hh := h x hx
    rw [eq,dot] at hh
    by_contra ne
    have pos : 0 < y i := (hy i).lt_of_ne (mem_supp.mp hi).symm
    exact hh.not_gt (sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hz j) (hy j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_right ((hz i).lt_of_ne ne) pos⟩)
  intro h w hw
  rw [dot,dot]
  apply sum_le_sum
  intro i _
  by_cases e : y i = 0
  · simp [e]
  rw [h i (mem_supp.mpr e)]
  exact mul_le_mul_of_nonneg_right (hw i) (hy i)

end GroupOptimization.GroupConstrainedIP.Certificates
