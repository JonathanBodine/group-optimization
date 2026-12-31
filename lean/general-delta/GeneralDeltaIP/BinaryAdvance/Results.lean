import GeneralDeltaIP.BinaryAdvance.Basic
import GeneralDeltaIP.BinaryTableCode.Results

/-! # Computing the rank-one update without indexing an empty set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)} {x y : Fin n → ZMod 2}
    {B : Matrix (Fin n) (Fin n) (ZMod 2)}

private theorem formula (B : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2)
    (i : Fin n) :
    let w := residual B x
    let P := StarCode.step ∅ (nz w)
    extend B x i =
      if i ∈ P then w else if ∃ j, j ∈ P ∧ B i j ≠ 0 then B i - w else B i := by
  dsimp only
  by_cases h : (nz (residual B x)).Nonempty
  · let j := (nz (residual B x)).min' h
    simp only [extend,StarCode.step,dite_eq_left h]
    change (if i = j then residual B x else B i - B i j • residual B x) =
      if i ∈ ({j} : Finset (Fin n)) then _ else if ∃ k, k ∈ ({j} : Finset (Fin n)) ∧ _ then _ else _
    simp only [mem_singleton,exists_eq_left]
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (B i j) with z|o <;> simp [*]
  simp [extend,StarCode.step,h]

theorem extendCode : ExtendCode := by
  intro Ω E n B x data row
  let w := fun i ↦ residual (B i) (x i)
  have a : SP E (fun i ↦ vector (w i)) := residualCode data row
  have mask := StarCode.stepCode a.len.empty (supportCode a)
  refine data.len.vec fun _ l j ↦ ?_
  have old := (data.pull l).get (i := fun i ↦ i.2) j
  have use := (mask.pull l).mem j
  have changeRow := old.len.any (R := fun (i : Steps n) k ↦
    k ∈ StarCode.step ∅ (nz (w i.1)) ∧ B i.1 i.2 k ≠ 0)
    fun _ p k ↦ ((mask.pull (p.trans l)).mem k).conj ((old.pull p).get (i := fun i ↦ i.2) k)
  refine (use.ite (a.pull l) (changeRow.ite (difference old (a.pull l)) old)).congr fun i ↦ ?_
  rw [formula]
  dsimp only [w]
  split_ifs <;> rfl

theorem tableCode : TableCode := tableCode_of extendCode

end GroupOptimization.GeneralDeltaIP.BinaryCode
