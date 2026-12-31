import GeneralDeltaChallenges.FlowTariff

/-! # Evaluating the auxiliary inequalities over two coefficient rings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {K : Type} [CommRing K] (k : ℤ →+* K) (x : Col V I → K)

theorem cap_row (d : Bool) :
    ((model f c trial).A.map k *ᵥ x) (.inl d) = k (cap trial d) * rate x := by
  simp [mulVec,dotProduct, Fintype.sum_sum_type, model,entry,rate]

theorem main_row (j : I) :
    ((model f c trial).A.map k *ᵥ x) (.inr (.inl j)) =
      rate x + ((k ∘ Values f j) ⬝ᵥ price x + ∑ i, charge x i j) := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,model,entry,
    rate,price,charge,u,apply_ite,ite_mul]

theorem bound_row (i j : I) (d : Bool) :
    ((model f c trial).A.map k *ᵥ x) (.inr (.inr (i,j,d))) =
      k (slope i j d) * (level x i (low (f j)) - level x i (high (f j))) +
      k (factor i j d) * charge x i j := by
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,model,Matrix.map_apply,
    Matrix.of_apply,entry,map_zero,zero_mul,sum_const_zero,zero_add,map_mul,axis,map_sub]
  have fact {T : Type} (a b : T) : k (u a b) = if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [u,h]
  simp only [fact, mul_sub, sub_mul, sum_sub_distrib]
  simp [level,charge,mul_ite,ite_mul,Prod.mk.injEq,ite_and]

theorem objective :
    (k ∘ (model f c trial).c) ⬝ᵥ x =
      if trial then rate x else ∑ i, charge x i i := by
  cases trial <;>
    simp [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,model,
      rate,charge,u,apply_ite,ite_mul]

omit [Fintype V] in
theorem rhs (y : Row I → ℤ) : (model f c trial).b ⬝ᵥ y = c ⬝ᵥ usage y := by
  simp [dotProduct,Fintype.sum_sum_type,model,usage]

section IntRows

theorem cap_int (w : Col V I → ℤ) (b : Bool) :
    ((model f c trial).A *ᵥ w) (.inl b) = cap trial b * rate w :=
  cap_row (f := f) (c := c) (trial := trial) (RingHom.id ℤ) w b

theorem main_int (w : Col V I → ℤ) (i : I) :
    ((model f c trial).A *ᵥ w) (.inr (.inl i)) =
      rate w + (Values f i ⬝ᵥ price w + ∑ j, charge w j i) :=
  main_row (f := f) (c := c) (trial := trial) (RingHom.id ℤ) w i

theorem bound_int (w : Col V I → ℤ) (i j : I) (b : Bool) :
    ((model f c trial).A *ᵥ w) (.inr (.inr (i,j,b))) =
      slope i j b * (level w i (low (f j)) - level w i (high (f j))) +
      factor i j b * charge w i j :=
  bound_row (f := f) (c := c) (trial := trial) (RingHom.id ℤ) w i j b

theorem obj_int (w : Col V I → ℤ) :
    (model f c trial).c ⬝ᵥ w = if trial then rate w else ∑ i, charge w i i :=
  objective (f := f) (c := c) (trial := trial) (RingHom.id ℤ) w

end IntRows

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
