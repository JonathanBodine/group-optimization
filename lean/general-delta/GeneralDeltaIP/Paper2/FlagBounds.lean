import GeneralDeltaIP.Paper2.FlagRepresentative

/-! # The sharp entry bounds in Lemma 2.5(1) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

namespace Frame

variable (F : Frame X Y h k r)

theorem estimate {m a s b : ℕ} {u : Fin m → ℚ} {T : Matrix (Fin m) (Fin n) ℚ}
    (hs : 0 < s) (ha : ∑ j, |u j| ≤ (a : ℚ)) (hb : ∀ i j, (s : ℚ) * |T i j| ≤ (b : ℚ))
    (j : Fin n) : (s : ℚ) * |(u ᵥ* T) j| ≤ a * (b : ℚ) := by
  have pos : 0 < (s : ℚ) := by exact_mod_cast hs
  rw [vecMul,dotProduct]
  calc
    _ ≤ (s : ℚ) * ∑ i, |u i * T i j| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) pos.le
    _ = ∑ i, |u i| * (s * |T i j|) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [abs_mul,mul_left_comm]
    _ ≤ ∑ i, |u i| * (b : ℚ) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb i j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr

theorem of_counts {w : Fin h → ℤ} {a : ℕ} (hw : Counts w a) :
    ∑ j, |intVec ℚ w j| ≤ (a : ℚ) := by
  have e (j) : |intVec ℚ w j| = (w j : ℚ) := abs_of_nonneg (by change (0 : ℚ) ≤ (w j : ℚ); exact_mod_cast hw.nonneg j)
  simp_rw [e]
  exact_mod_cast hw.mass

theorem short_first {w : Fin h → ℤ} (hw : Counts w (F.A.s-1)) (j) :
    |F.A.lift w j| ≤ ((rho X - 1 : ℕ) : ℚ) := by
  have h := estimate F.A.pos (of_counts hw) F.A.scaled j
  have hp : 0 < (F.A.s : ℚ) := by exact_mod_cast F.A.pos
  have hle : (F.A.s : ℚ) ≤ rho X := by exact_mod_cast F.A.le
  apply le_of_mul_le_mul_left _ hp
  apply h.trans
  rw [Nat.cast_sub F.A.pos,Nat.cast_sub (rho_pos X),Nat.cast_one]
  linarith

theorem short_second {w : Fin h → ℤ} {z : Fin r → ℤ} (hz : Counts z F.B.s) (j) :
    |(F.increment w z ᵥ* F.T) j| ≤ ((r * rho Y : ℕ) : ℚ) := by
  have hp : (1 : ℚ) ≤ F.B.s := by exact_mod_cast F.B.pos
  have bound : ∑ i, |F.increment w z i| ≤ ((r * F.B.s : ℕ) : ℚ) := by
    calc
      _ ≤ ∑ _ : Fin r, (F.B.s : ℚ) := by
        refine sum_le_sum fun i _ ↦ abs_le.mpr ?_
        have h : (0 : ℚ) ≤ z i := by exact_mod_cast hz.nonneg i
        have he : (z i : ℚ) ≤ F.B.s := by exact_mod_cast hz.entry i
        unfold increment
        exact ⟨by linarith [Int.fract_lt_one (F.A.lift w (F.col i))],
          (sub_le_self _ (Int.fract_nonneg _)).trans he⟩
      _ = _ := by simp
  have s := estimate (T := F.T) F.B.pos bound (fun i ↦ F.B.scaled (F.J i)) j
  refine le_of_mul_le_mul_left (s.trans ?_) (zero_lt_one.trans_le hp)
  push_cast
  exact le_of_eq (by ring)

theorem short_zero {w : Fin h → ℤ} {z : Fin r → ℤ} (hx : X = ⊥)
    (hz : Counts z F.B.s) (j) : |F.candidate w z j| ≤ (rho Y : ℚ) := by
  have e : F.A.lift w = 0 :=
    Submodule.mem_bot ℚ |>.mp (hx.le (F.A.lift_mem _))
  have hz' : F.increment w z = intVec ℚ z := by
    ext i
    simp [increment,e,intVec]
  rw [candidate,e,zero_add,hz']
  have hs := estimate (T := F.T) F.B.pos (of_counts hz) (fun i ↦ F.B.scaled (F.J i)) j
  exact le_of_mul_le_mul_left hs (by exact_mod_cast F.B.pos : 0 < (F.B.s : ℚ))

theorem short_general {w : Fin h → ℤ} {z : Fin r → ℤ}
    (hw : Counts w (F.A.s-1)) (hz : Counts z F.B.s) (j) :
    |F.candidate w z j| ≤ ((rho X - 1 + r * rho Y : ℕ) : ℚ) := by
  rw [candidate,Pi.add_apply,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (F.short_first hw j) (F.short_second hz j))

end Frame
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
