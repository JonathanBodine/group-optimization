import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow

section

variable (H : SignedGraph (Fin n) (Fin m))

def ternaryExtendedFormulation_aux_dir (i : Fin m) (v : Fin n) : ℝ :=
  (if v = H.left i then 1 else 0) - (if v = H.right i then 1 else 0)

def ternaryExtendedFormulation_aux_div :
    (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun t := ∑ i, t i • ternaryExtendedFormulation_aux_dir H i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,smul_smul]

theorem ternaryExtendedFormulation_aux_cut (p : Fin n → ℝ) (i : Fin m) :
    (∑ v, p v * ternaryExtendedFormulation_aux_dir H i v) = p (H.left i) - p (H.right i) := by
  simp [ternaryExtendedFormulation_aux_dir,mul_sub,mul_ite,sum_sub_distrib]

/-- Decompose a potential into level cuts by successively raising its minimum. -/
private theorem ternaryExtendedFormulation_aux_levels (z : Fin m → ℝ) (hz : 0 ≤ z) (e : Fin m)
    (hc : ∀ X, e ∈ cut H X → 2 * z e ≤ ∑ i ∈ cut H X, z i) (p : Fin n → ℝ) :
    2 * z e * |p (H.left e) - p (H.right e)| ≤
      ∑ i, z i * |p (H.left i) - p (H.right i)| := by
  suffices aux : ∀ k : ℕ, ∀ p : Fin n → ℝ, ∀ b : ℝ, (∀ v, b ≤ p v) →
      (univ.filter fun v ↦ b < p v).card ≤ k →
      2 * z e * |p (H.left e) - p (H.right e)| ≤
        ∑ i, z i * |p (H.left i) - p (H.right i)| by
    obtain ⟨u,_,hu⟩ := exists_min_image univ p ⟨H.left e,mem_univ _⟩
    exact aux n p (p u) (fun v ↦ hu v (mem_univ _)) (by simpa using card_filter_le univ (fun v ↦ p u < p v))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p b hb hk
    let X := univ.filter fun v ↦ b < p v
    by_cases hn : X.Nonempty
    · obtain ⟨u,hu,hmin⟩ := exists_min_image X p hn
      have hu' := (mem_filter.mp hu).2
      let p' := fun v ↦ max (p v) (p u)
      have lt : (univ.filter fun v ↦ p u < p' v) ⊂ X := by
        refine ssubset_iff_of_subset (fun v hv ↦ ?_) |>.mpr ⟨u,hu,by simp [p']⟩
        exact mem_filter.mpr ⟨mem_univ _,hu'.trans (by simpa [p'] using (mem_filter.mp hv).2)⟩
      have h := ih _ ((card_lt_card lt).trans_le hk) p' (p u) (fun v ↦ le_max_right ..) le_rfl
      have diff (i : Fin m) :
          |p (H.left i) - p (H.right i)| = |p' (H.left i) - p' (H.right i)| +
            if i ∈ cut H X then (p u - b) else 0 := by
        have h1 (v) (hv : v ∈ X) : p' v = p v := max_eq_left (hmin v hv)
        have h2 (v) (hv : v ∉ X) : p v = b :=
          le_antisymm (le_of_not_gt fun h ↦ hv (mem_filter.mpr ⟨mem_univ _,h⟩)) (hb v)
        have h3 (v) (hv : v ∉ X) : p' v = p u := max_eq_right (by rw [h2 v hv]; exact hu'.le)
        by_cases l : H.left i ∈ X <;> by_cases r : H.right i ∈ X
        · simp [show i ∈ cut H X ↔ ¬ (H.left i ∈ X ↔ H.right i ∈ X) from by rw [cut,mem_filter]; simp [SignedCycles.crosses],l,r,h1 _ l,h1 _ r]
        · simp [show i ∈ cut H X ↔ ¬ (H.left i ∈ X ↔ H.right i ∈ X) from by rw [cut,mem_filter]; simp [SignedCycles.crosses],l,r,h1 _ l,h2 _ r,h3 _ r]
          have := hmin _ l
          rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
          ring
        · simp [show i ∈ cut H X ↔ ¬ (H.left i ∈ X ↔ H.right i ∈ X) from by rw [cut,mem_filter]; simp [SignedCycles.crosses],l,r,h1 _ r,h2 _ l,h3 _ l]
          have := hmin _ r
          rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
          ring
        · simp [show i ∈ cut H X ↔ ¬ (H.left i ∈ X ↔ H.right i ∈ X) from by rw [cut,mem_filter]; simp [SignedCycles.crosses],l,r,h2 _ l,h2 _ r,h3 _ l,h3 _ r]
      simp_rw [diff,mul_add,mul_ite,mul_zero]
      rw [sum_add_distrib,← sum_filter,← sum_mul, show (univ.filter fun i ↦ i ∈ cut H X) = cut H X by ext; simp]
      apply add_le_add h
      split
      · exact mul_le_mul_of_nonneg_right (hc X ‹_›) (sub_nonneg.mpr hu'.le)
      · exact mul_nonneg (sum_nonneg fun i _ ↦ hz i) (sub_nonneg.mpr hu'.le)
    · have eq (v) : p v = b := le_antisymm (le_of_not_gt fun hv ↦
        hn ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩) (hb v)
      simp [eq]

/-- The single-commodity case of Schrijver, Theorem 7.2. Separating zero from the
image of the capacity box would contradict the cut inequalities on level sets. -/
theorem ternaryExtendedFormulation_aux_flow (z : Fin m → ℝ) (hz : 0 ≤ z) (e : Fin m)
    (hc : ∀ X, e ∈ cut H X → 2 * z e ≤ ∑ i ∈ cut H X, z i) :
    ∃ t : Fin m → ℝ, (∀ i, |t i| ≤ z i) ∧ t e = -z e ∧
      ternaryExtendedFormulation_aux_div H t = 0 := by
  let D := ternaryExtendedFormulation_aux_div H
  let B := Set.Icc (-z) (Function.update z e (-z e))
  suffices h : (0 : Fin n → ℝ) ∈ D '' B by
    obtain ⟨t,⟨lo,hi⟩,ht⟩ := h
    have he : t e = -z e := le_antisymm (by simpa using hi e) (lo e)
    refine ⟨t,fun i ↦ abs_le.mpr ⟨lo i,?_⟩,he,ht⟩
    by_cases eq : i = e
    · subst i; rw [he]; exact neg_le_self (hz e)
    simpa [eq] using hi i
  by_contra no
  obtain ⟨f,u,lt,gt⟩ := geometric_hahn_banach_point_closed
    ((convex_Icc _ _).linear_image D) (isCompact_Icc.image D.continuous_of_finiteDimensional).isClosed no
  let p := fun v ↦ f (Pi.basisFun ℝ (Fin n) v)
  let r := fun i ↦ p (H.left i) - p (H.right i)
  have pr (i) : f (ternaryExtendedFormulation_aux_dir H i) = r i := by
    have h := congrArg f ((Pi.basisFun ℝ (Fin n)).sum_repr (ternaryExtendedFormulation_aux_dir H i))
    simp only [Pi.basisFun_repr,map_sum,map_smul,smul_eq_mul] at h
    rw [← h,show r i = _ from (ternaryExtendedFormulation_aux_cut H p i).symm]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  let t := fun i ↦ if i = e ∨ 0 ≤ r i then -z i else z i
  have ht : t ∈ B := by
    constructor
    · intro i
      simp only [Pi.neg_apply,t]
      split <;> first | exact le_rfl | exact neg_le_self (hz i)
    · intro i
      by_cases eq : i = e
      · simp [t,eq]
      simp only [Function.update_of_ne eq,t]
      split <;> first | exact le_rfl | exact neg_le_self (hz i)
  have pos := lt.trans (gt _ ⟨t,ht,rfl⟩)
  change f 0 < f (∑ i, t i • ternaryExtendedFormulation_aux_dir H i) at pos
  simp only [map_zero,map_sum,map_smul,smul_eq_mul,pr] at pos
  have hu : 2 * z e * |r e| ≤ ∑ i, z i * |r i| :=
    ternaryExtendedFormulation_aux_levels H z hz e hc p
  rw [← add_sum_erase _ _ (mem_univ e)] at hu pos
  have neg : ∑ i ∈ univ.erase e, t i * r i = -∑ i ∈ univ.erase e, z i * |r i| := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [t,(mem_erase.mp hi).1,false_or]
    split
    · rw [abs_of_nonneg ‹_›,neg_mul]
    · rw [abs_of_neg (lt_of_not_ge ‹_›),mul_neg,neg_neg]
  rw [neg,show t e = -z e by simp [t]] at pos
  nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (r e)) (hz e)]

end
end GroupOptimization.DeltaModularIP
end
