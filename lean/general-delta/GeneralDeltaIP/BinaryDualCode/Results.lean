import GeneralDeltaChallenges.BinaryDual
import GeneralDeltaIP.BinaryAdvance.Basic

/-! # Computing a dual matrix and reading off an ordered basis -/

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Matrix GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

theorem identityCode (ncols : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ matrix (1 : Matrix (Fin (n i)) (Fin (n i)) (ZMod 2))) := by
  refine ncols.vec fun _ l j ↦ ?_
  refine (ncols.pull l).vec fun _ t k ↦ ?_
  exact ((j.pull t).eqFin k).iff fun i ↦ by simp [Matrix.one_apply]

theorem dualCode_of (scan : TableCode) : DualCode := by
  intro Ω E r n A ncols a
  have red := scan ncols a
  have eye := identityCode ncols
  refine transposeCode (A := fun i ↦ 1 - table (A i)) ?_ ncols
  refine ncols.vec fun _ l j ↦ ?_
  exact difference ((eye.pull l).get (i := fun i ↦ i.2) j)
    ((red.pull l).get (i := fun i ↦ i.2) j)

theorem keysCode_of (scan : TableCode) (ncols : SP E (fun i ↦ .idx (n i)))
    (a : SP E (fun i ↦ matrix (A i))) :
    SP E (fun i ↦ .mask (keys (A i))) := by
  have red := scan ncols a
  refine ncols.mask fun _ l j ↦ ?_
  have row := (red.pull l).get (i := fun i ↦ i.2) j
  refine (row.len.any (R := fun i k ↦ table (A i.1) i.2 k ≠ 0)
    (fun _ t k ↦ (row.pull t).get (i := fun i ↦ i.2) k)).iff fun i ↦ ?_
  simp [keys, pivots, funext_iff]

theorem basisCode_of (scan : TableCode) (math : BasisResult) : BasisCode := by
  intro Ω E r n A ncols a
  have mask := keysCode_of scan ncols a
  have ids := mask.orderedIndices (r := fun i ↦ (keys (A i)).card) fun _ ↦ rfl
  refine ⟨mask.card.congr (fun i ↦ congrArg Value.idx (math (A i)).2.2.2), ids, ?_⟩
  refine mask.card.vec fun _ l j ↦ ?_
  have key := (ids.pull l).get (i := fun i ↦ i.2) j
  exact ((scan ncols a).pull l).get (i := fun i ↦ order (A i.1) i.2) key

end GroupOptimization.GeneralDeltaIP.BinaryCode
