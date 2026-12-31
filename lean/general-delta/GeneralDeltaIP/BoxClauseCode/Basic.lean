import GeneralDeltaChallenges.BoxPricing
import GeneralDeltaIP.WalkCode.Traffic
import TrimodularIP.Timing.ShiftCode

/-! # Computing the lower candidate and its two signed readings

The initial integer quotient is taken on the integer machine. The
remaining tests only require rational arithmetic and table lookups.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open GroupSFM GroupSFM.Machine TrimodularIP.Margin
open Clause (Literal)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {t : ∀ i, Fin (n i) → ℤ}

theorem floorCode {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (gridData : Binary src (fun i ↦ .integerVector (t i))) :
    Binary src (fun i ↦ .integerVector (floor (t i))) := by
  refine TrimodularIP.Program.computeAct seed gridData fun D hs h ↦ ?_
  exact TrimodularIP.Short.Translation.divideCode (d := fun _ ↦ 2) hs h
    ((Run.const D 2).castQ)

namespace RoundCode

variable {u : ∀ i, Literal (Fin (n i))}

theorem flag {s : Ω → Bool} (key : SP E (fun i ↦ Numbering.binary.key (s i))) :
    SP E (fun i ↦ .bit (decide (s i = true))) :=
  (key.eqFin (WalkLP.side true)).iff fun _ ↦ Numbering.binary.e.symm.injective.eq_iff

theorem optionCode (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .rat (option (t i) (u i))) := by
  obtain ⟨j,b⟩ := WalkLP.nodeParts floors.len key
  have z := floors.entry j
  exact ((flag b).ite (z.addQ (Run.oneQ E)) z).congr fun i ↦ by
    cases h : (u i).2 <;> simp [option,h]

theorem highCode (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .rat (high (t i) (u i))) := by
  have bit := flag (WalkLP.nodeParts floors.len key).2
  have y := optionCode floors key
  exact (bit.ite y y.negQ).congr fun i ↦ by cases h : (u i).2 <;> simp [high, act, h]

theorem lowCode (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .rat (low (t i) (u i))) := by
  obtain ⟨j,b⟩ := WalkLP.nodeParts floors.len key
  have z := floors.entry j
  exact ((flag b).ite z (z.addQ (Run.oneQ E)).negQ).congr fun i ↦ by
    cases h : (u i).2 <;> simp [low, option, act, h]

theorem oddCode (gridData : SP E (fun i ↦ .integerVector (t i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .bit (decide ((u i).2 = true → t i (u i).1 % 2 = 1))) := by
  obtain ⟨j,b⟩ := WalkLP.nodeParts floors.len key
  have z := floors.entry j
  refine (flag b).imp (((gridData.entry j).eqQ ((z.addQ z).addQ (Run.oneQ E))).iff ?_)
  intro i
  norm_cast
  unfold floor
  omega

end RoundCode

end GroupOptimization.GeneralDeltaIP.Stable.Box
