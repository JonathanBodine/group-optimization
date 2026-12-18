import GroupOptimization.Minimization.Programs

/-!
# Root resource bounds for fixed-group applications
-/

namespace GroupOptimization.GroupSFM.Machine

def Cost.silent (a : Cost) := a.calls = 0 ∧ a.seen = 0

theorem Cost.silent.join {a b : Cost} (ha : a.silent) (hb : b.silent) :
    (a.join b).silent := by
  simp [Cost.silent, Cost.join, ha.1, ha.2, hb.1, hb.2]

theorem Cost.silent.many {n : ℕ} {a : Fin n → Cost} (h : ∀ i, (a i).silent) :
    (Cost.many a).silent := by
  simp only [Cost.many, Cost.silent]
  constructor
  · exact Finset.sum_eq_zero fun i _ ↦ (h i).1
  · exact Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ (h i).2.le)

theorem WithLiterals.Exec.silent {p : WithLiterals.Code} {x : Value} {a : Cost} {y : Value}
    (h : WithLiterals.Exec Machine.silent p x a y) : a.silent := by
  induction h with
  | prim => exact ⟨rfl, rfl⟩
  | ask h => exact False.elim h
  | pair _ _ h k | comp _ _ h k | branchT _ _ h k | branchF _ _ h k => exact h.join k
  | tab _ _ h k => exact h.join (Cost.silent.many k)
  | loop _ _ _ h k l => exact h.join (k.join (Cost.silent.many l))

/-- A bound used in proofs. Neither d nor its exponential is a machine input. -/
def workSize (d m : ℕ) := (d+2)^(12*m)

variable {Ω : Type*} {E : Env Ω} {d m n : Ω → ℕ}

theorem work_dim (hm : ∀ u, 0 < m u) :
    Time (fun u ↦ workSize (d u) (m u)) d := by
  refine Small.base.mono fun u ↦ ?_
  exact (Nat.le_add_right _ _).trans (Nat.le_self_pow (by have := hm u; omega) _)

theorem work_group : Time (fun u ↦ workSize (d u) (m u)) m := by
  refine Small.base.mono fun u ↦ (Nat.lt_two_pow_self (n := m u)).le.trans ?_
  exact (Nat.pow_le_pow_left (show 2 ≤ d u + 2 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem work_choices (hn : ∀ u, n u ≤ d u) :
    Time (fun u ↦ workSize (d u) (m u)) (fun u ↦ (n u + 1)^(12 * (m u - 1))) := by
  refine Small.base.mono fun u ↦ ?_
  exact (Nat.pow_le_pow_left (show n u + 1 ≤ d u + 2 by have := hn u; omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem work_exponent {m : ℕ} (hm : 0 < m) (d B k : ℕ) :
    (workSize d m + B + 2)^k ≤ (d+2+B)^(13*k*m) := by
  have he : workSize d m + B + 2 ≤ (d+2+B)^(13*m) := by
    have hd : workSize d m ≤ (d+2+B)^(12*m) := Nat.pow_le_pow_left (by omega) _
    have hq : d+2+B ≤ (d+2+B)^(12*m) := Nat.le_self_pow (by omega) _
    calc
      _ ≤ (d+2+B)^(12*m) * 2 := by omega
      _ ≤ (d+2+B)^(12*m) * (d+2+B) := Nat.mul_le_mul_left _ (by omega)
      _ = (d+2+B)^(12*m+1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [show 13*k*m = 13*m*k from Nat.mul_right_comm .., pow_mul]
  exact Nat.pow_le_pow_left he k

end GroupOptimization.GroupSFM.Machine
