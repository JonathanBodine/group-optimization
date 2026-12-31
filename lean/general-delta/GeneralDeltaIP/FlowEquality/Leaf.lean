import GeneralDeltaChallenges.FlowEqualityTransmit
import GeneralDeltaIP.FlowEquality.Stock

/-! # Recovering the scaling at each terminal -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
  {f : I → Dart V} {τ : Terminals V w}

private def matching (x : State V) : Fn V I :=
  if x.2 then variableAt (.inr x.1) else -variableAt (.inr x.1)

theorem variableAt_ne {V I : Type} (e : I ⊕ V) : variableAt e ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Pol V I) (Fn V I))).mpr
    (MvPolynomial.X_ne_zero _)

private theorem matching_ne (i : Port w) : matching (I := I) (τ i) ≠ 0 := by
  unfold matching
  split <;> simp [variableAt_ne]

private theorem absent (leaf : Leaves f τ) (z : Port w) (i : I) :
    (f i).tail ≠ hole τ z ∧ mate (f i).head ≠ hole τ z := by
  have no (x y) (adj : (directed f).Adj x y) : x ≠ hole τ z := by
    intro eq
    have t := congrArg Prod.fst eq
    have e := leaf z x y adj t
    exact mate_distinct _ (eq.symm.trans e)
  exact ⟨no _ _ ⟨i,Or.inl ⟨rfl,rfl⟩⟩,no _ _ ⟨i,Or.inr ⟨rfl,rfl⟩⟩⟩

variable [Fintype V] [Fintype I]

private theorem only (leaf : Leaves f τ) (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1)
    (z : Port w) (x : State V) :
    generic f c x (hole τ z) = if x = τ z then matching (τ z) else 0 := by
  rw [generic_eq,adjacency,Matrix.sum_apply,sum_eq_single (.inr (τ z).1)]
  · rw [base]
    obtain ⟨v,b⟩ := x
    unfold hole
    obtain ⟨u,d⟩ := τ z
    cases b <;> cases d <;> simp [leftEnd,rightEnd,matching,alt,mate,variableAt,eq_comm]
    split <;> simp
  · intro e _ ne
    cases e with
    | inl i =>
      have ⟨a,b⟩ := absent leaf z i
      simp [alt,leftEnd,rightEnd,a,b]
    | inr v =>
      have h : v ≠ (τ z).1 := fun eq ↦ ne (congrArg Sum.inr eq)
      have a : (v,true) ≠ hole τ z := fun e ↦ h (congrArg Prod.fst e)
      have b : (v,false) ≠ hole τ z := fun e ↦ h (congrArg Prod.fst e)
      simp [leftEnd,rightEnd,alt,a,b]
  simp

private theorem slot (leaf : Leaves f τ) (sep : Separated τ)
    (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1)
    (i k : Port w) :
    inv f c (hole τ k) (τ i) * matching (τ i) = if k = i then 1 else 0 := by
  have eq := congrArg (fun A ↦ A (hole τ k) (hole τ i))
    (Matrix.nonsing_inv_mul _ (generic_unit f c base))
  have same : hole τ k = hole τ i ↔ k = i :=
    ⟨fun e ↦ by have m := congrArg Prod.fst e; exact sep m,fun e ↦ e ▸ rfl⟩
  simpa [Matrix.mul_apply,only leaf c base,mul_ite,Matrix.one_apply,same,inv] using eq

theorem leaf_scale (leaf : Leaves f τ) (sep : Separated τ)
    (γ : I → G) (j : AddChar G ℂ) (s : Fn V I) (i) :
    (colored f γ τ j s).col (τ i) = scale s i.1 • (plain f τ).col (τ i) := by
  ext k
  apply mul_right_cancel₀ (matching_ne (τ := τ) (I := I) i)
  simp only [colored,plain,expose,Matrix.col_apply,of_apply,Pi.smul_apply,smul_eq_mul,
    mul_assoc,slot leaf sep _ (baseline γ j),slot leaf sep (fun _ ↦ 1) (fun _ ↦ rfl)]
  by_cases e : k = i <;> simp [e,scale]

end GroupOptimization.GeneralDeltaIP.Flow.Equality
