import GeneralDeltaIP.Paper6.ChartLiftTwo

/-! # Reading the two active slots as ordered differences -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign
open scoped Classical

variable {n p k d : ℕ} {V : Type} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}

variable {u v : Fin 3 → V}

theorem chain (sum : ∀ x : V → ℚ, diff u v x 2 = diff u v x 0 + diff u v x 1)
    (onto : ∀ s t : ℚ, ∃ x, diff u v x 0 = s ∧ diff u v x 1 = t) :
    u 0 ≠ v 0 ∧ u 1 ≠ v 1 ∧
      ((v 0 = u 1 ∧ u 0 ≠ v 1) ∨ (v 1 = u 0 ∧ u 1 ≠ v 0)) := by
  obtain ⟨x,hx,hx'⟩ := onto 1 1
  have a : u 0 ≠ v 0 := by intro eq; simp [diff,eq] at hx
  have b : u 1 ≠ v 1 := by intro eq; simp [diff,eq] at hx'
  refine ⟨a,b,?_⟩
  by_cases h : v 0 = u 1
  · left
    refine ⟨h,fun eq ↦ ?_⟩
    unfold diff at hx hx'
    rw [h,eq] at hx
    linarith
  right
  refine ⟨?_,Ne.symm h⟩
  by_contra ne
  let f : V → ℚ := fun z ↦ if z = u 0 ∨ z = u 1 then 1 else 0
  have contradiction := sum f
  simp only [diff, f,ne,b.symm,a.symm,h,or_false,or_true,false_or,true_or,ite_false,ite_true] at contradiction
  split_ifs at contradiction <;> norm_num at contradiction

theorem swap_layout (tu : (layout T a b).IsTotallyUnimodular)
    (full : LinearIndependent ℚ (rat (twin T a b)).row) :
    (layout T b a).IsTotallyUnimodular ∧ LinearIndependent ℚ (rat (twin T b a)).row := by
  let φ := Equiv.swap (0 : Fin (p+2)) (Fin.succ 0)
  let ψ : Fin n ⊕ Fin 3 → Fin n ⊕ Fin 3 := Sum.map id (Equiv.swap 0 1)
  have tail (i : Fin p) : φ i.succ.succ = i.succ.succ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _))
  have eq : layout T b a = (layout T a b).submatrix φ ψ := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      simp only [submatrix_apply,show φ 0 = Fin.succ 0 from Equiv.swap_apply_left ..]
      cases j with
      | inl j => rfl
      | inr j => fin_cases j <;> rfl
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        simp only [submatrix_apply,show φ (Fin.succ 0) = 0 from Equiv.swap_apply_right ..]
        cases j with
        | inl j => rfl
        | inr j => fin_cases j <;> rfl
      | succ i =>
        rw [submatrix_apply,tail]
        cases j <;> rfl
  refine ⟨eq.symm ▸ tu.submatrix φ ψ,?_⟩
  have e : twin T b a = (twin T a b).submatrix φ id :=
    Matrix.ext fun i j ↦ congrArg (fun M ↦ M i (.inl j)) eq
  rw [e]
  exact full.comp φ φ.injective

theorem three_sites (a b c : V) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    Injective ![a,b,c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ab,Ne.symm bc,Ne.symm ac]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
