import GeneralDeltaIP.FlowEquality.Ignore

/-! # The rank cost of deleting a set of sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {w : ℕ}
  (f : I → Dart V) (X : Finset V) (c : I ⊕ V → ℂ)

private theorem unchanged (x y : State V) (a : x.1 ∉ X) (b : y.1 ∉ X) :
    generic f c x y = generic f (trim f X c) x y := by
  rw [generic_eq,generic_eq,adjacency,adjacency,Matrix.sum_apply,Matrix.sum_apply]
  refine sum_congr rfl fun e _ ↦ ?_
  cases e with
  | inr v => rfl
  | inl i =>
    by_cases t : (f i).tail.1 ∈ X ∨ (f i).head.1 ∈ X
    · have r : ¬((f i).tail = x ∧ mate (f i).head = y) := by
        rintro ⟨rfl,rfl⟩
        exact t.elim a b
      have s : ¬((f i).tail = y ∧ mate (f i).head = x) := by
        rintro ⟨rfl,rfl⟩
        exact t.elim b a
      simp [leftEnd,rightEnd,alt,r,s]
    simp [trim,t]

private theorem loss :
    (generic f c - generic f (trim f X c)).rank ≤ 4*X.card := by
  let D : Matrix (both X) (State V) (Fn V I) := of fun i ↦ Pi.single i.val 1
  have zero (x) (h : D *ᵥ x = 0) (i : State V) (m : i.1 ∈ X) : x i = 0 := by
    simpa [D,mulVec] using congrFun h ⟨i,in_both.mpr m⟩
  refine (rank_restrict _ D D ?_).trans ?_
  · intro x y hx hy
    unfold mulVec dotProduct
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases a : i.1 ∈ X
    · rw [zero x hx i a,zero_mul]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun j _ ↦ ?_
    by_cases b : j.1 ∈ X
    · rw [zero y hy j b,mul_zero]
    simp only [Matrix.sub_apply,unchanged f X c i j a b,sub_self,zero_mul]
  rw [Fintype.card_coe,both,card_product,card_univ,Fintype.card_bool]
  omega

theorem exposure_loss (base : ∀ v, c (.inr v) = 1) (τ : Terminals V w) (s : Fn V I) :
    (expose τ (inv f c) s - expose τ (inv f (trim f X c)) s).rank ≤ 4*X.card := by
  let A := generic f c
  let B := generic f (trim f X c)
  have ha : IsUnit A.det := generic_unit f _ base
  have hb : IsUnit B.det := generic_unit f _ (trim_base f X c base)
  have eq : inv f c - inv f (trim f X c) = B⁻¹ * (B-A) * A⁻¹ := by
    rw [Matrix.mul_sub,B.nonsing_inv_mul hb,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_assoc,A.mul_nonsing_inv ha,Matrix.mul_one]
    rfl
  have rank : (inv f c - inv f (trim f X c)).rank ≤ 4*X.card := by
    rw [eq]
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [← neg_sub A,← neg_one_smul (Fn V I)]
    exact (rank_scale _ _).trans (loss f X c)
  have disp : expose τ (inv f c) s - expose τ (inv f (trim f X c)) s =
      scales s w * (inv f c - inv f (trim f X c)).submatrix (hole τ) id := by
    ext
    simp [scales,expose,mul_sub]
  rw [disp]
  exact (rank_mul_le_right _ _).trans ((rank_submatrix_le _ _ _).trans rank)

end GroupOptimization.GeneralDeltaIP.Flow.Equality
