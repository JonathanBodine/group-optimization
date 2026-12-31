import GeneralDeltaChallenges.BinarySweep
import GroupOptimization.Minimization.Masks

/-! # Bounded storage and iteration for binary row elimination -/

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Matrix GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n k : Ω → ℕ}

theorem matrixStorage
    {A : ∀ i, ℕ → Matrix (Fin (m i)) (Fin (n i)) (ZMod 2)}
    {I : Ω → ℕ → ℕ → Prop} (rows : Time E.N m) (cols : Time E.N n) :
    Storage E k (fun i t ↦ matrix (A i t)) I := by
  constructor
  · simp only [matrix, vector, Value.words, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    exact (((rows.mul ((cols.add cols).add (.const 1))).add rows).add (.const 1)).pull Sigma.fst
  · refine (Small.const 0).mono fun i ↦ ?_
    simp only [matrix, vector, Value.width, Finset.sup_le_iff]
    exact fun _ _ _ _ ↦ le_rfl

theorem zeroCode (rows : SP E (fun i ↦ .idx (m i)))
    (cols : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ matrix (0 : Matrix (Fin (m i)) (Fin (n i)) (ZMod 2))) := by
  refine rows.vec fun _ l _ ↦ ?_
  refine (cols.pull l).vec fun D _ _ ↦ ?_
  exact (Run.no D).congr fun _ ↦ by simp

theorem tableCode_of (advance : ExtendCode) : TableCode := by
  intro Ω E r n A cols data
  have store : Storage E r (fun i t ↦ matrix (scan (A i) t)) (fun _ _ _ ↦ True) :=
    matrixStorage cols.idx_time cols.idx_time
  have init : SP E (fun i ↦ matrix (scan (A i) 0)) := zeroCode cols cols
  refine data.len.fold init store fun _ l j curr ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2) j
  refine (advance (B := fun i : Steps r ↦ scan (A i.1) i.2.val) curr row).congr fun i ↦ ?_
  rw [scan, dite_eq_left i.2.isLt]

end GroupOptimization.GeneralDeltaIP.BinaryCode
