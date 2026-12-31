import GeneralDeltaChallenges.ReadingBox
import GeneralDeltaIP.WalkCode.Matrix

/-! # Reading the signed row and the corresponding endpoint -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.BoundsCode

open Matrix GroupSFM.Machine
open Stable.Clause (Literal)
open Stable.Box (act)
open Stable.WalkLP (states nodeParts side)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {I : ∀ i, Box (N i)} {z : ∀ i, Fin (N i) → ℤ}
    {e : ∀ i, Literal (Fin (N i))} {u : ∀ i, Literal (Fin (m i))}
    {v : ∀ i, Fin (m i) → ℤ}

private theorem flag {s : Ω → Bool} (key : SP E (fun i ↦ Stable.Numbering.binary.key (s i))) :
    SP E (fun i ↦ .bit (decide (s i = true))) :=
  (key.eqFin (side true)).iff fun _ ↦ Stable.Numbering.binary.e.symm.injective.eq_iff

theorem rhsCode (pins : SP E (fun i ↦ (I i).input))
    (offset : SP E (fun i ↦ .integerVector (z i)))
    (key : SP E (fun i ↦ (states (N i)).key (e i))) :
    SP E (fun i ↦ .rat (rhs (I i) (z i) (e i))) := by
  obtain ⟨j,b⟩ := nodeParts offset.len key
  have val := offset.entry j
  have hi := (pins.snd.entry j).subQ val
  have lo := val.subQ (pins.fst.entry j)
  exact ((flag b).ite hi lo).congr fun i ↦ by cases h : (e i).2 <;> simp [rhs,h]

theorem unitCode (size : SP E (fun i ↦ .idx (m i)))
    (key : SP E (fun i ↦ (states (m i)).key (u i))) :
    SP E (fun i ↦ .integerVector (unit (u i))) := by
  obtain ⟨j,b⟩ := nodeParts size key
  have sign := (flag b).ite (Run.oneQ E) (Run.oneQ E).negQ
  refine size.vector fun D l a ↦ ?_
  refine ((a.eqFin (j.pull l)).ite (sign.pull l) (Run.zeroQ D)).congr fun i ↦ ?_
  by_cases eq : i.2 = (u i.1).1 <;> cases h : (u i.1).2 <;> simp [unit,eq,h,act]

theorem matchesCode (size : SP E (fun i ↦ .idx (m i)))
    (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (key : SP E (fun i ↦ (states (N i)).key (e i)))
    (target : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .bit (decide (row (A i) (e i) = v i))) := by
  obtain ⟨j,b⟩ := nodeParts matrix.len key
  have vec := matrix.get (i := fun i ↦ (e i).1) j
  refine (size.all (R := fun i a ↦ row (A i) (e i) a = v i a) ?_).iff
    fun _ ↦ funext_iff.symm
  intro D l a
  have val := (vec.pull l).entry a
  have entry : SP D (fun i ↦ .rat (row (A i.1) (e i.1) i.2)) :=
    (((flag b).pull l).ite val val.negQ).congr fun i ↦ by
      cases h : (e i.1).2 <;> simp [row,act,h]
  exact (entry.eqQ ((target.pull l).entry a)).iff fun _ ↦ by norm_cast

end GroupOptimization.GeneralDeltaIP.Gain.Reading.BoundsCode
