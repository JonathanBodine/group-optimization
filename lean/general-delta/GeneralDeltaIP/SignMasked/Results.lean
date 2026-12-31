import GeneralDeltaChallenges.SignPairs
import GroupOptimization.TU.Basic

/-! # Masking coordinates and reversing a stacked row preserve total unimodularity -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Matrix
open scoped Classical

variable {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ}

theorem maskColumns (h : B.IsTotallyUnimodular) (p : Fin n → Prop) [DecidablePred p] :
    (Matrix.of fun i j ↦ if p j then B i j else 0).IsTotallyUnimodular := by
  intro k f g hf hg
  by_cases keep : ∀ j, p (g j)
  · have eq : (Matrix.of fun i j ↦ if p j then B i j else 0).submatrix f g =
        B.submatrix f g := by
      ext i j
      simp [keep]
    rw [eq]
    exact h k f g hf hg
  obtain ⟨j, drop⟩ := not_forall.mp keep
  rw [det_eq_zero_of_column_eq_zero j (fun i ↦ by simp [drop])]
  exact ⟨0, rfl⟩

theorem maskRows (h : B.IsTotallyUnimodular) (p : Fin r → Prop) [DecidablePred p] :
    (Matrix.of fun i j ↦ if p i then B i j else 0).IsTotallyUnimodular :=
  (maskColumns h.transpose p).transpose

theorem masked : Masked := by
  intro r n B h S a b
  exact maskColumns h (allowed S a b)

theorem stack_neg {x : Fin n → ℤ} (h : (stack B x).IsTotallyUnimodular) :
    (stack B (-x)).IsTotallyUnimodular := by
  let s : Fin (r+1) → ℤˣ := fun i ↦ if i = 0 then -1 else 1
  have eq : stack B (-x) = Matrix.of fun i j ↦
      (s i : ℤ) * stack B x i j * ((1 : ℤˣ) : ℤ) := by
    ext i j
    cases i using Fin.cases <;> simp [stack, s] <;> rfl
  rw [eq]
  exact Polyhedra.tu_signs h s (fun _ ↦ 1)

end GroupOptimization.GeneralDeltaIP.SignTable
