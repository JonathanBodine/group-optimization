import GeneralDeltaIP.FlowEquality.Arrives

/-! # Derivatives cannot reach isolated supports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I : Type} [Fintype V] {f : I → Dart V} {X Y : Finset V}
  {S : Finset (State V)} {x y : State V} {d : Var V I}

private theorem off (cut : Isolated f S X Y) (varies : Varies f Y d)
    (c : I ⊕ V → ℂ) (e : I ⊕ V) (m : trim f X c e ≠ 0) (live : d (variableAt e) ≠ 0)
    (a : Arrives f S X (leftEnd f e)) (b : Arrives f S X (rightEnd f e)) : False := by
  cases e with
  | inr v => exact live (varies.1 v)
  | inl i =>
    by_cases t : (f i).tail.1 ∈ X ∨ (f i).head.1 ∈ X
    · exact m (by simp [trim,t])
    push Not at t
    have p := a.toAccess t.1
    have q := b.toAccess (show (rightEnd f (.inl i)).1 ∉ X from t.2)
    rcases varies.2 i live with g|g
    · exact cut _ p (.step q ⟨i,Or.inr ⟨rfl,rfl⟩⟩ (by simp [leftEnd,mate,t.1])) g
    exact cut (f i).head (.step p ⟨i,Or.inl ⟨rfl,rfl⟩⟩ (by simp [t.2])) q g

variable [Fintype I]

private theorem entry (cut : Isolated f S X Y) (varies : Varies f Y d)
    (c : I ⊕ V → ℂ) (a : Arrives f S X x) (b : Arrives f S X y) :
    d (generic f (trim f X c) x y) = 0 := by
  change (generic f (trim f X c)).map d x y = 0
  rw [derive_generic,adjacency,Matrix.sum_apply]
  apply sum_eq_zero
  intro e _
  by_cases m : trim f X c e = 0
  · simp [m,GainGraphs.fieldConst,alt]
  by_cases l : d (variableAt e) = 0
  · simp [l,alt]
  by_cases h : leftEnd f e = x ∧ rightEnd f e = y
  · obtain ⟨rfl,rfl⟩ := h
    exact (off cut varies c e m l a b).elim
  by_cases r : leftEnd f e = y ∧ rightEnd f e = x
  · obtain ⟨rfl,rfl⟩ := r
    exact (off cut varies c e m l b a).elim
  simp [alt,h,r]

theorem ignore (cut : Isolated f S X Y) (varies : Varies f Y d)
    (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1)
    (a : Arrives f S X (mate x)) (b : Arrives f S X (mate y)) :
    d (inv f (trim f X c) x y) = 0 := by
  let A := generic f (trim f X c)
  have unit : IsUnit A.det := generic_unit f _ (trim_base f X c base)
  have sk := skew_inverse A (generic_skew f _) unit
  change A⁻¹.map d x y = 0
  rw [derive_inv _ _ unit,Matrix.neg_apply,neg_eq_zero,Matrix.mul_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases yj : A⁻¹ y j = 0
  · have eq : A⁻¹ j y = -A⁻¹ y j := congrArg (fun T ↦ T y j) sk
    simp [eq,yj]
  have bj := trim_reach c base b yj
  apply mul_eq_zero_of_left
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases xi : A⁻¹ x i = 0
  · rw [xi,zero_mul]
  exact mul_eq_zero_of_right _ (entry cut varies c (trim_reach c base a xi) bj)

end GroupOptimization.GeneralDeltaIP.Flow.Equality
