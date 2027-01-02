import TrimodularIP.Positive.Sampling

/-! # Independent draws from a finite distribution (§10, Step 4)

Probabilities are written as finite sums. The joint mass of a tuple is
the product of the individual probabilities, so tuples with repetitions
are included before applying the union bound.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Positive.Independent

open Finset Function
open scoped Classical

variable {α J K : Type} [Fintype α] [Fintype J] [Fintype K] {w : α → ℝ}

def joint (w : α → ℝ) (x : J → α) := ∏ j, w (x j)

def failure (w : α → ℝ) (good : (J → α) → Prop) :=
  ∑ x : J → α, if good x then 0 else joint w x

theorem total (J : Type) [Fintype J] [DecidableEq J] (hw : ∑ a, w a = 1) :
    ∑ x : J → α, joint w x = 1 := by
  simpa only [hw,prod_const_one,joint] using
    (Fintype.prod_sum (fun (_ : J) (a : α) ↦ w a)).symm

omit [Fintype α] in
theorem joint_nonneg (hw : ∀ a, 0 ≤ w a) (x : J → α) : 0 ≤ joint w x :=
  Finset.prod_nonneg fun i _ ↦ hw (x i)

theorem failure_nonneg (hw : ∀ a, 0 ≤ w a) (good : (J → α) → Prop) :
    0 ≤ failure w good := by
  apply sum_nonneg
  intro x _
  split
  · exact le_rfl
  exact joint_nonneg hw x

/-- Marginalizing to any ordered list of distinct coordinates leaves
the product distribution on that list. -/
theorem marginal (hw : ∑ a, w a = 1) (u : K → J) (hu : Injective u)
    (good : (K → α) → Prop) :
    failure w (fun x ↦ good (x ∘ u)) = failure w good := by
  let C := ↥((Set.range u)ᶜ : Set J)
  let r : K ⊕ C ≃ J :=
    (Equiv.sumCongr (Equiv.ofInjective u hu) (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range u))
  let e : (J → α) ≃ (K → α) × (C → α) :=
    (r.symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow K C α)
  have split (x : J → α) : joint w x = joint w (e x).1 * joint w (e x).2 := by
    unfold joint
    rw [← r.prod_comp (fun i ↦ w (x i)),Fintype.prod_sum_type]
    rfl
  calc
    _ = ∑ p : (K → α) × (C → α), (if good p.1 then 0 else joint w p.1) * joint w p.2 := by
      apply Fintype.sum_equiv e
      intro x
      change (if good (x ∘ u) then 0 else joint w x) =
        (if good (x ∘ u) then 0 else joint w (e x).1) * joint w (e x).2
      rw [split,ite_mul,zero_mul]
    _ = failure w good := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro y _
      change (∑ z : C → α, (if good y then 0 else joint w y) * joint w z) = _
      rw [← mul_sum,total C hw,mul_one]

/-- A union bound over all ordered choices of distinct sample indices.
Using all maps to count the choices costs at most |J|^|K|. -/
theorem union_bound (hn : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) (J : Type) [Fintype J]
    (good : (K → α) → Prop) :
    failure w (fun x : J → α ↦ ∀ u : K → J, Injective u → good (x ∘ u)) ≤
      (Fintype.card J : ℝ) ^ Fintype.card K * failure w good := by
  let cost := fun (x : J → α) (u : K → J) ↦ if good (x ∘ u) then 0 else joint w x
  let bad := fun x u ↦ if Injective u then cost x u else 0
  have hn' (x : J → α) (u : K → J) : 0 ≤ bad x u := by
    unfold bad cost
    split_ifs <;> first | exact le_rfl | exact joint_nonneg hn _
  calc
    _ ≤ ∑ x : J → α, ∑ u : K → J, bad x u := by
      apply sum_le_sum
      intro x _
      split
      · exact sum_nonneg fun u _ ↦ hn' x u
      next h =>
        push Not at h
        obtain ⟨u,hu,hx⟩ := h
        exact (show joint w x = bad x u by simp [bad,cost,hu,hx]).le.trans
          (single_le_sum (fun v _ ↦ hn' x v) (mem_univ u))
    _ ≤ ∑ _u : K → J, failure w good := by
      rw [sum_comm]
      apply sum_le_sum
      intro u _
      by_cases hu : Injective u
      · simp only [bad,hu,ite_true]
        exact (marginal hw u hu good).le
      simpa [bad,hu] using failure_nonneg hn good
    _ = _ := by simp

theorem exists_of_failure_lt_one (hw : ∑ a, w a = 1)
    {good : (J → α) → Prop} (h : failure w good < 1) :
    ∃ x, good x := by
  by_contra! he
  simp [failure,he,total J hw] at h

end GroupOptimization.TrimodularIP.Positive.Independent
