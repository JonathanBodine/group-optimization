module

public import GroupOptimization.Minimization.WithLiterals
public import GroupOptimization.Statements.RationalTape

/-!
# Determinism and size bounds for rational oracle programs
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Machine

open GroupOptimization.RationalTape

namespace Value

theorem mask_injective {n : ℕ} : Function.Injective (@mask n) := by
  intro A B h
  unfold mask at h
  injection h with _ hf
  ext i
  simpa using congrFun hf i

end Value

variable {o : Oracle} {p : WithLiterals.Code} {x y z : Value} {a b : Cost}

private theorem sq_le (k : ℕ) : k ≤ k^2 := by
  cases k with
  | zero => decide
  | succ k => exact Nat.le_self_pow (by decide) _

theorem Cost.many_le {n : ℕ} {a : Fin n → Cost} (i : Fin n) :
    (a i).time ≤ (many a).time ∧ (a i).seen ≤ (many a).seen ∧ (a i).bits ≤ (many a).bits :=
  ⟨le_trans (Finset.single_le_sum (f := fun j ↦ (a j).time)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_right _ _),
    Finset.le_sup (f := fun j ↦ (a j).seen) (Finset.mem_univ i),
    Finset.le_sup (f := fun j ↦ (a j).bits) (Finset.mem_univ i)⟩

theorem Cost.many_calls {n : ℕ} {a : Fin n → Cost}
    (h : ∀ i, (a i).calls ≤ (a i).time) : (many a).calls ≤ (many a).time :=
  le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i) (Nat.le_add_right _ _)

/-- Time pays for all queries and bounds even the expanded tree sizes with no sharing.
Every register visible on entry or exit is accounted for by the width field. -/
theorem WithLiterals.Exec.sized (h : WithLiterals.Exec o p x a y) :
    a.calls ≤ a.time ∧ x.words ≤ a.time ∧ x.width ≤ a.bits ∧
      y.words ≤ a.time ∧ y.width ≤ a.bits := by
  induction h with
  | @prim _ x y h =>
    have := sq_le (x.words + y.words + 1)
    simp only [Cost.step]
    omega
  | @ask _ x _ _ =>
    have := sq_le (x.words + 1 + 1)
    simp only [Cost.query, Cost.answer, Cost.step, Value.words, Value.width]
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
      have := sq_le (n + 1)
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
