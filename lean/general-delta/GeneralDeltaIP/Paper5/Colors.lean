import GeneralDeltaIP.Paper5.Characters

/-! # The two-class case of the Pfaffian test

On a consistently oriented subgraph with opposite classes of ports the
two diagonal blocks vanish identically. In that case free pair tests suffice,
and the reciprocal normalization can use scale one. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Wick
open scoped Classical

open private bothTests bothFree residual_block whole from GeneralDeltaIP.FlowEquality.Low

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
    {f : I → Dart V} {γ : I → G} {τ : Terminals V w}

/-- A choice of one state per physical vertex, constant along each arc
and agreeing with the two port classes. -/
structure Colors (f : I → Dart V) (τ : Terminals V w) (b : State V → Bool) : Prop where
  rev : ∀ x, b (mate x) = !b x
  agree : ∀ i, b (f i).tail = b (f i).head
  fixed : ∀ z, b (τ z) = z.1

private theorem inverse_zero {K U : Type} [Field K] [Fintype U] [DecidableEq U]
    (A : Matrix U U K) (unit : IsUnit A.det) (b : U → Bool)
    (zero : ∀ x y, b x = b y → A x y = 0) (x y : U) (same : b x = b y) :
    A⁻¹ x y = 0 := by
  let d := fun i ↦ if b i then (1 : K) else 0
  have e : diagonal d * A + A * diagonal d = A := by
    ext u v
    rw [Matrix.add_apply, diagonal_mul, mul_diagonal]
    by_cases h : b u = b v
    · simp [zero _ _ h]
    cases hu : b u <;> cases hv : b v <;> simp_all [d]
  have inv := congrArg (fun M ↦ A⁻¹ * M * A⁻¹) e
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ A A⁻¹,
    Matrix.mul_nonsing_inv A unit, Matrix.mul_one, ← Matrix.mul_assoc A⁻¹ A,
    Matrix.nonsing_inv_mul A unit, Matrix.one_mul, Matrix.one_mul] at inv
  have entry := congrArg (fun M : Matrix U U K ↦ M x y) inv
  simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, d, same] at entry
  cases h : b y <;> simp [h] at entry <;> first | exact entry | exact entry.symm

variable [Fintype I] [Fintype V] {b : State V → Bool}

theorem Colors.zero (hc : Colors f τ b) (γ : I → G) (j : AddChar G ℂ)
    (d : Bool) (u v : Fin w) : response f γ τ j (d,u) (d,v) = 0 := by
  have diff (e : I ⊕ V) : b (leftEnd f e) ≠ b (rightEnd f e) := by
    cases e with
    | inl i => simp [leftEnd, rightEnd, hc.rev, hc.agree]
    | inr a =>
      change b (a,true) ≠ b (mate (a,true))
      simp [hc.rev]
  have vanish (x y : State V) (same : b x = b y) : generic f (twist γ j) x y = 0 := by
    unfold generic poly adjacency
    rw [Matrix.map_apply, Matrix.sum_apply]
    suffices h : (∑ e, alt (leftEnd f e) (rightEnd f e)
        (MvPolynomial.X e * MvPolynomial.C (twist γ j e)) x y) = 0 by rw [h, map_zero]
    refine sum_eq_zero fun e _ ↦ ?_
    have nd : ¬(leftEnd f e = x ∧ rightEnd f e = y) := by
      rintro ⟨rfl,rfl⟩; exact diff _ same
    have nd' : ¬(leftEnd f e = y ∧ rightEnd f e = x) := by
      rintro ⟨rfl,rfl⟩; exact diff _ same.symm
    simp [alt, nd, nd']
  exact inverse_zero _ (generic_unit f _ (baseline γ j)) b vanish
    (hole τ (d,u)) (hole τ (d,v)) (by simp [hole, hc.rev, hc.fixed])

theorem Colors.rank (hc : Colors f τ b) [Fintype G] {h : ℕ} (size : Fintype.card G ≤ h)
    (γ : I → G) (j : AddChar G ℂ) (P : List (Probe w (Fn V I))) (len : P.length ≤ 4*h)
    (eq : ∀ M, Test Prod.fst M → M.length ≤ 4 →
      (∀ x ∈ M, Free (fun j ↦ block (response f γ τ j)) P x) →
      pf (block (response f γ τ 1)) M = pf (block (response f γ τ j)) M) :
    (residual (response f γ τ 1) (response f γ τ j) 1).rank ≤ 16*h*h := by
  let A := response f γ τ
  have card : Fintype.card (AddChar G ℂ × Fin P.length) ≤ 4*h*h := by
    rw [Fintype.card_prod, Fintype.card_fin, AddChar.card_eq, Nat.mul_comm]
    exact Nat.mul_le_mul len size
  refine (rank_restrict _ (bothTests A P) (bothTests A P) ?_).trans ?_
  · intro x y hx hy
    apply whole
    intro d e
    rw [residual_block]
    by_cases he : d = e
    · subst e
      have z (j : AddChar G ℂ) : (A j).submatrix (Prod.mk d) (Prod.mk d) = 0 := by
        ext u v; exact hc.zero γ j d u v
      simp [block, show response f γ τ = A from rfl, z]
    have act := eq [(d,fun i ↦ x (d,i)),(e,fun i ↦ y (e,i))]
      (by cases d <;> cases e <;> simp_all [Test]) (by simp)
      (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          exact ⟨bothFree A P x hx d, bothFree A P y hy e⟩)
    rw [pair, pair] at act
    simp [act, scale]
  · rw [Fintype.card_prod, Fintype.card_bool]
    have num : 16*h*h = 2*(4*h*h) + 2*(4*h*h) := by ring
    rw [num]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ card) (Nat.mul_le_mul_left _ card)

end GroupOptimization.GeneralDeltaIP.Paper.S5
