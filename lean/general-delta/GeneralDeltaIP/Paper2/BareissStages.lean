import GeneralDeltaIP.Paper2.BareissSweep

/-! # Iterating a polynomial work and bit bound a fixed number of times -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion

variable {r n t x : ℕ} {Q : Grid r n}

def allowance (n B t : ℕ) := (n+B+2)^(20^(t+1))

theorem allowance_succ (n B t : ℕ) :
    allowance n B (t+1) = allowance n B t ^ 20 := by
  unfold allowance
  rw [pow_succ 20 (t+1),pow_mul]

theorem allowance_mono {a b : ℕ} (h : a ≤ b) (n B : ℕ) :
    allowance n B a ≤ allowance n B b :=
  Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h))

theorem allowance_min (n B t : ℕ) : n+B+2 ≤ allowance n B t :=
  Nat.le_pow (by positivity)

theorem allowance_four (n B t : ℕ) : 4 ≤ allowance n B t := by
  refine (show 4 ≤ (n+B+2)^2 from Nat.pow_le_pow_left (by omega : 2 ≤ n+B+2) 2).trans ?_
  apply Nat.pow_le_pow_right (by omega)
  rw [pow_succ]
  have : 0 < 20^t := by positivity
  omega

theorem growth (h : n+2 ≤ x) : x+16+stageWork n x ≤ x^20 := by
  have a : work n x ≤ 256*x^2 := by
    unfold work
    nlinarith [Nat.pow_le_pow_left (by omega : n+1 ≤ x) 2]
  have t : stageWork n x ≤ x * (10*x) * (256*x^2) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) a
  have z := Nat.pow_le_pow_left (show 2 ≤ x by omega) 16
  have u := Nat.mul_le_mul_left (x^4) z
  rw [← pow_add] at u
  nlinarith [Nat.le_self_pow (n := 4) (by decide) x]

theorem input_small (Q : Grid r n) (t : ℕ) : Small ⟨Q,1⟩ (allowance n (length Q) t) := by
  have a := allowance_min n (length Q) t
  refine ⟨(fits_height Q).mono ?_,fits_one n (Nat.one_le_pow _ _ (by decide))⟩
  exact (Nat.lt_size_self _).le.trans (pow_mono ((height_size Q).trans (by omega)))

theorem stages_ok (prim : Cap.content Q = 1) (h : r ≤ n) (t : ℕ) (ht : t ≤ r) :
    let a := stages h 0 ⟨Q,1⟩ t
    let b := allowance n (length Q) t
    Done Q a.val (r-t) ∧ a.Within b (2^b) ∧ Small a.val b := by
  induction t with
  | zero =>
    refine ⟨⟨⟨Matrix.mul_one Q,isUnit_one⟩,fun k hk ↦ ?_⟩,
      (Run.control_cost 4 _).time (allowance_four _ _ _),input_small Q 0⟩
    omega
  | succ t ih =>
    obtain ⟨d,c,u⟩ := ih (by omega)
    let i : Fin r := ⟨r-(t+1),by omega⟩
    have idx : r-t = i.val+1 := by dsimp [i]; omega
    rw [idx] at d
    obtain ⟨out,cost⟩ := stage_ok d prim u h
    let x := allowance n (length Q) t
    have m : n+2 ≤ x := (show n+2 ≤ n+length Q+2 by omega).trans (allowance_min _ _ _)
    have g := growth m
    dsimp only [stages]
    rw [dite_eq_left (show t < r by omega),allowance_succ]
    refine ⟨out,?_,cost.small.mono (by change x + stageWork n x ≤ x^20; omega)⟩
    refine ((c.space (pow_mono (Nat.le_add_right x (stageWork n x)))).seq
      ((Run.control_cost 16 ()).seq cost.cost)).mono ?_ (pow_mono ?_)
    · change x+(16+stageWork n x) ≤ x^20
      omega
    change x + stageWork n x ≤ x^20
    omega

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion
