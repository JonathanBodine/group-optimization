import GeneralDeltaIP.GraphToGuide.Results
import GeneralDeltaIP.GraphResidueAct.Results
import GeneralDeltaIP.GraphOddDistance.Results
import GeneralDeltaIP.GraphEndpointsCode.Results
import GeneralDeltaIP.CoreFind.Active

/-! # Constructing a guide from parity without an extra certificate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading Actual Subdivision StarRepair
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

theorem fromParity {Ω : Type} {E : Env Ω} {I : Ω → Instance} {D k : ℕ}
    (arg : Act E (fun i ↦ (I i).input)) (promised : ∀ i, (I i).Promised D)
    (few : ∀ i, (oddExceptions (I i).A).card ≤ k) (pos : ∀ i, 0 < (I i).n) :
    Computes E (fun i ↦ target D (Nat.log 2 D + k) (I i)) := by
  have seed := Program.seedOfFull (I := I) arg (fun i ↦ (promised i).1) pos
  have res := residueAct (A := fun i ↦ (I i).A) seed arg.fst
  refine Core.chooseAct seed (arg.pair res) fun F data ↦ ?_
  have n := data.fst.snd.snd.len
  have mat := (Core.screenCode (A := fun i ↦ residue (I i).A) n data.snd).1
  obtain ⟨a,z⟩ := endpointsCode mat
  exact toGuideCode D (Nat.log 2 D + k) (I := I) data.fst (n.add (Run.one F)) a z promised
    (fun i ↦ le_trans (oddDistance (I i) (promised i)) (Nat.add_le_add_left (few i) _))

end GroupOptimization.GeneralDeltaIP.GraphGuide
