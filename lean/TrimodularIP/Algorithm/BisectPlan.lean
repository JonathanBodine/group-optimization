import TrimodularIP.Algorithm.QueryPlan

/-! # Threshold query count of the bisection in Step 2 of Theorem 3.6 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

/-- The plan stops before asking a question if the interval already has
length at most one, even when the supplied fuel is larger. -/
def bisectPlan : ℕ → ℤ → ℤ → QueryPlan ℤ ℤ
  | 0, a, _ => .done a
  | k+1, a, b =>
    if b ≤ a+1 then .done a
    else
      let m := (a+b)/2
      .ask m fun yes ↦ if yes then bisectPlan k m b else bisectPlan k a m

theorem bisectPlan_done (k : ℕ) (a b : ℤ) (h : b ≤ a+1) :
    bisectPlan k a b = .done a := by
  cases k <;> simp [bisectPlan,h]

theorem bisectPlan_run (k : ℕ) (a b : ℤ) (q : ℤ → Bool) :
    (bisectPlan k a b).run q = bisect q k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [bisectPlan,bisect]
    split
    · rfl
    dsimp only
    rw [QueryPlan.run]
    cases q ((a+b)/2) <;> simp [ih]

theorem bisectPlan_depth_pow (k : ℕ) (a b : ℤ) (d : ℕ) (h : (b-a).toNat ≤ 2^d) :
    (bisectPlan k a b).depth ≤ d := by
  induction k generalizing a b d with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [bisectPlan]
    split
    · exact Nat.zero_le _
    cases d with
    | zero =>
      rw [pow_zero] at h
      omega
    | succ d =>
      rw [pow_succ] at h
      dsimp only
      rw [QueryPlan.depth]
      simp only [Bool.false_eq_true,ite_false,ite_true]
      exact Nat.succ_le_succ (max_le (ih _ _ d (by omega)) (ih _ _ d (by omega)))

theorem bisectPlan_depth (k : ℕ) (a b : ℤ) :
    (bisectPlan k a b).depth ≤ Nat.clog 2 (b-a).toNat :=
  bisectPlan_depth_pow k a b _ (Nat.le_pow_clog (by decide : 1 < 2) _)

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- Only the bisection queries are counted here. The first threshold
test at the lower endpoint is made separately in Step 1. -/
def trialValuePlan (X : UnitBox ι n) (ℓ : Fin n → ℤ) : QueryPlan ℤ ℤ :=
  let B := X.objectiveBound ℓ
  bisectPlan (2*B+1).size (-(B:ℤ)) ((B:ℤ)+1)

theorem trialValuePlan_run (X : UnitBox ι n) (ℓ : Fin n → ℤ) (q : ℤ → Bool) :
    (X.trialValuePlan ℓ).run q = X.trialValue ℓ q :=
  bisectPlan_run _ _ _ q

theorem trialValuePlan_depth (X : UnitBox ι n) (ℓ : Fin n → ℤ) :
    (X.trialValuePlan ℓ).depth ≤ Nat.clog 2 (2 * X.objectiveBound ℓ + 1) := by
  let B := X.objectiveBound ℓ
  have h : ((B:ℤ)+1 - (-(B:ℤ))).toNat = 2*B+1 := by omega
  have hd := bisectPlan_depth (2*B+1).size (-(B:ℤ)) ((B:ℤ)+1)
  rw [h] at hd
  exact hd

end GroupOptimization.TrimodularIP.UnitBox
