import GeneralDeltaChallenges.SignProgram
import TrimodularIP.SearchCode.Binary

/-! # Input and intermediate storage bounds for signing a binary matrix -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {N r n : Ω → ℕ}

theorem ternaryTime {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (rows : Time N r) (cols : Time N n) (bound : ∀ i j k, |B i j k| ≤ 1) :
    Time N (fun i ↦ size (.integerMatrix (B i))) := by
  have row := (cols.add cols).add (.const 1)
  have words : Time N (fun i ↦ (Value.integerMatrix (B i)).words) := by
    simp only [Value.integerMatrix, Value.words, Value.integerVector, Value.rats_words,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ((rows.mul row).add rows).add (.const 1)
  refine words.add ((Small.const 3).mono fun i ↦ ?_)
  refine Finset.sup_le fun j _ ↦ Value.rats_width fun k ↦ ?_
  obtain ⟨lo, hi⟩ := abs_le.mp (bound i j k)
  have val : B i j k = 0 ∨ B i j k = 1 ∨ B i j k = -1 := by omega
  rcases val with h | h | h <;> rw [h] <;> decide

theorem sourceTime {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    (rows : Time N r) (cols : Time N n) :
    Time N (fun i ↦ size (source (A i))) := by
  have row := (cols.add cols).add (.const 1)
  have words : Time N (fun i ↦ (BinaryCode.matrix (A i)).words) := by
    simp only [BinaryCode.matrix, BinaryCode.vector, Value.words, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact ((rows.mul row).add rows).add (.const 1)
  have mat : Time N (fun i ↦ size (BinaryCode.matrix (A i))) :=
    words.add ((Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ le_rfl)
  have dim : Time N (fun i ↦ size (.idx (n i))) := (cols.add (.const 1)).add (.const 0)
  have data := (dim.add mat).add (.const 1)
  refine (((Small.const (size (.pair (.idx 1) (.rat 1)))).add data).add (.const 1)).mono fun i ↦ ?_
  exact (size_pair ..).trans (Nat.add_le_add_right (Nat.add_le_add_left (size_pair ..) _) _)

end GroupOptimization.GeneralDeltaIP.SignTable
