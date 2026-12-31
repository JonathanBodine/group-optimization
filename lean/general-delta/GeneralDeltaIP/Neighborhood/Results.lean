import GeneralDeltaChallenges.ReadFrame
import GeneralDeltaIP.CutPrice.Compile
import GeneralDeltaIP.RegularFromCap.Saturated
import GeneralDeltaIP.DisplayTransfer.Results
import GeneralDeltaIP.BitPrograms.Results

/-! # A nearby readable display needs no additional input basis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates
open RecoverRegular
open private independent sameRows from GeneralDeltaIP.RegularFromCap.Saturated

theorem recoverBasis : RecoverBasis := by
  intro E read D C k
  apply Gain.Cut.compile
  let Ω := Gain.Cut.Source (around E C k) D
  let src := fun i : Ω ↦ i.input
  have arg : Binary src src := Act.arg _ rfl
  choose R given cap near using fun i : Ω ↦ i.valid
  obtain ⟨r,A,code,eq⟩ := read (n := fun i : Ω ↦ i.n) (X := R) (z := fun i ↦ i.z)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst)
    (bitData_iff.mpr arg.snd.snd.snd) given
  have rows : Binary src (fun i ↦ .integerMatrix (independent (A i))) := by
    refine Binary.map arg.fst (bitData_iff.mp code) fun F data ↦ ?_
    have mat : SP F (fun i ↦ .mat (overQ (A i))) := data
    exact mat.pickRows (mat.greedyOrder mat.len.empty (fun _ ↦ rfl))
  refine (rows.pair arg.snd.snd.snd).result fun i ↦ ?_
  let B : Gain.Block i.n := ⟨_,independent (A i),i.z⟩
  have span : Cap.rowSpace B.T = R i := (sameRows _).2.trans (eq i)
  exact ⟨B,rfl,⟨(sameRows _).1,span.symm ▸ cap i,by rw [span]; exact given i⟩,
    by rw [span]; exact near i,by simp⟩

theorem neighborhood : Neighborhood := by
  intro E read split price D C k g pos le
  have solve := Gain.displayTransfer E (fun n X ↦ ∃ z, E n X z) C pos
    (fun _ _ z ok ↦ ⟨z,ok⟩) split (price C pos) g k
  exact Gain.convertPricing _ _ _ _ (recoverBasis _ read D C k)
    (Gain.useNearby _ _ _ _ _ le solve)

end GroupOptimization.GeneralDeltaIP.Terminals
