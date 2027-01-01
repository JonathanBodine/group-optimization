import GeneralDeltaIP.Paper2.FlagChoice

/-! # A polynomial range for testing all candidate entries, including rejected ones -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

namespace Frame
variable {F : Frame X Y h k r} (b : F.Bound D)

include b in
theorem left_bound {w : Fin h → ℤ} (hw : Counts w D) (j) :
    |F.A.lift w j| ≤ ((D*D : ℕ) : ℚ) := by
  have t := estimate F.A.pos (of_counts hw) F.A.scaled j
  have hs : (1:ℚ) ≤ F.A.s := by exact_mod_cast F.A.pos
  refine (le_mul_of_one_le_left (abs_nonneg _) hs).trans (t.trans ?_)
  push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast b.left) (by positivity)

include b in
theorem bound_candidate {w : Fin h → ℤ} {z : Fin r → ℤ} (hw : Counts w D) (hz : Counts z D)
    (j) : |F.candidate w z j| ≤ ((D*D+r*D*D : ℕ) : ℚ) := by
  have hp : (1 : ℚ) ≤ F.B.s := by exact_mod_cast F.B.pos
  have hd := hp.trans (show (F.B.s : ℚ) ≤ D by exact_mod_cast F.B.le.trans b.right)
  have mass : ∑ i, |F.increment w z i| ≤ ((r * D : ℕ) : ℚ) := by
    calc
      _ ≤ ∑ _ : Fin r, (D : ℚ) := by
        refine sum_le_sum fun i _ ↦ abs_le.mpr ?_
        have h : (0 : ℚ) ≤ z i := by exact_mod_cast hz.nonneg i
        have he : (z i : ℚ) ≤ D := by exact_mod_cast hz.entry i
        unfold increment
        exact ⟨by linarith [Int.fract_lt_one (F.A.lift w (F.col i))],
          (sub_le_self _ (Int.fract_nonneg _)).trans he⟩
      _ = _ := by simp
  have s := estimate (T := F.T) F.B.pos mass (fun i ↦ F.B.scaled (F.J i)) j
  rw [candidate,Pi.add_apply,Nat.cast_add]
  refine (abs_add_le _ _).trans (add_le_add (left_bound b hw j) ?_)
  refine (le_mul_of_one_le_left (abs_nonneg _) hp).trans (s.trans ?_)
  push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast b.right) (by positivity)

end Frame
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
