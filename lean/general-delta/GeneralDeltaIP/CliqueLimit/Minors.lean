import GeneralDeltaIP.CliqueLimit.Number
import GeneralDeltaChallenges.CliqueFlat

/-! # Alternating indices and consecutive bordered minors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique.Limit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {P : Finset ℚ} {n : ℕ} {s u v w d f : ℚ}

theorem steps (h : InPalette P (pattern n s u v w d f)) {k : ℕ} (size : 2*k ≤ n) :
    (stepMatrix k d f).det ∈ P ∧ (stepMatrix k f d).det ∈ P := by
  let a : Fin k → Axis n := fun i ↦ .inr ⟨2*i.val,by omega⟩
  let b : Fin k → Axis n := fun i ↦ .inr ⟨2*i.val+1,by omega⟩
  have eq : (pattern n s u v w d f).submatrix a b = stepMatrix k d f := by
    ext i j
    simp only [pattern,stepMatrix,submatrix_apply,a,b,fromBlocks_apply₂₂,of_apply,
      Fin.ext_iff,Fin.lt_def,Fin.le_def]
    split_ifs <;> first | rfl | omega
  have eq' : (pattern n s u v w d f).submatrix b a = (stepMatrix k f d)ᵀ := by
    ext i j
    simp only [pattern,stepMatrix,submatrix_apply,a,b,fromBlocks_apply₂₂,of_apply,
      transpose_apply,Fin.ext_iff,Fin.lt_def,Fin.le_def]
    split_ifs <;> first | rfl | omega
  exact ⟨by rw [← eq]; exact h a b,by rw [← det_transpose,← eq']; exact h b a⟩

theorem border (h : InPalette P (pattern n s u v w d d)) {k : ℕ} (size : k ≤ n) :
    (borderMatrix k s u v w d).det ∈ P := by
  let a : Axis k → Axis n := Sum.map id (Fin.castLE size)
  have eq : (pattern n s u v w d d).submatrix a a = borderMatrix k s u v w d := by
    ext (i|i) (j|j) <;> simp [pattern,borderMatrix,a,Fin.ext_iff]
  rw [← eq]
  exact h a a

end GroupOptimization.GeneralDeltaIP.Clique.Limit
