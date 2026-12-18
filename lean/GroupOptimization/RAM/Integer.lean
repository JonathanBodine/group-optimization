import GroupOptimization.Minimization.Resources

/-!
# Determinism, oracle silence and size bounds for integer programs
-/

namespace GroupOptimization.GroupSFM.Machine

variable {p : WithLiterals.ICode} {x y z : Value} {a b : Cost}

private theorem le_square (j : ℕ) : j ≤ j^2 := by
  cases j
  · decide
  · exact Nat.le_self_pow (by decide) _

theorem WithLiterals.IExec.sized (h : WithLiterals.IExec p x a y) :
    a.calls ≤ a.time ∧ x.words ≤ a.time ∧ x.width ≤ a.bits ∧
      y.words ≤ a.time ∧ y.width ≤ a.bits := by
  induction h with
  | rational he => exact he.sized
  | @divide _ _ x y _ _ _ =>
    have := le_square (x.words + y.words + 1)
    simp only [Cost.step]
    omega
  | pair _ _ ih jh =>
    simp only [Cost.join, Value.words, Value.width]
    omega
  | comp _ _ ih jh | branchT _ _ ih jh | branchF _ _ ih jh =>
    simp only [Cost.join]
    omega
  | @tab _ _ _ _ n b y _ _ ih jh =>
    have h1 := Cost.many_calls (a := b) fun i ↦ (jh i).1
    have h2 : (Value.vec n y).words ≤ (Cost.many b).time := by
      have hs : ∑ i, (y i).words ≤ ∑ i, (b i).time :=
        Finset.sum_le_sum fun i _ ↦ (jh i).2.2.2.1
      have := le_square (n + 1)
      simp only [Value.words, Cost.many]
      omega
    have h3 : (Value.vec n y).width ≤ (Cost.many b).bits :=
      Finset.sup_le fun i _ ↦ (jh i).2.2.2.2.trans (Cost.many_le (a := b) i).2.2
    simp only [Cost.join]
    omega
  | @loop _ _ _ _ _ b n c y _ _ _ ih jh kh =>
    have h1 := Cost.many_calls (a := c) fun i ↦ (kh i).1
    have h2 : (y n).words ≤ (b.join (.many c)).time ∧
        (y n).width ≤ (b.join (.many c)).bits := by
      cases n with
      | zero => simp only [Cost.join]; omega
      | succ n =>
        have ht := kh ⟨n, Nat.lt_succ_self n⟩
        have hm := Cost.many_le (a := c) ⟨n, Nat.lt_succ_self n⟩
        simp only [Cost.join] at *
        omega
    simp only [Cost.join] at *
    omega

end GroupOptimization.GroupSFM.Machine
