import GeneralDeltaChallenges.DisplayIP
import GeneralDeltaIP.PathGround.Results
import GeneralDeltaIP.PathCode.Results
import GeneralDeltaIP.CutPrice.Compile
import GeneralDeltaIP.Replication.Spectrum

/-! # Building a new signed comparison after copying columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem applyPath : ApplyPath := by
  intro D k
  apply Cut.compile
  let R := Cut.Source (copied (nearMatrix D k)) D
  let src := fun i : R ↦ i.input
  have arg : Binary src src := Binary.arg _ _
  choose n π X z surj copy ok eq using fun i : R ↦ i.valid
  choose Y hz dist using ok
  choose m A rawEq spaceEq simple roots using fun i ↦ (hz i).2
  have data : Binary src (fun i ↦ .pair (z i) (Path.labels (π i))) :=
    arg.snd.snd.snd.congr eq
  have mat : Binary src (fun i ↦ raw (A i)) := data.fst.congr rawEq
  have code : Binary src (fun i ↦ raw (Path.expand (π i) (A i))) :=
    Binary.map arg.fst (mat.pair data.snd) fun _ h ↦ Path.expandCode h.fst h.snd
  refine code.result fun i ↦ ⟨Replication.copies (Y i) (π i),⟨?_,_,_,rfl,?_,?_,?_⟩,?_⟩
  · rw [Replication.rho_copies (surj i)]
    exact (hz i).1
  · rw [Path.space_eq (π i) (A i) (surj i),spaceEq]
  · exact Path.shape (π i) (A i) (simple i)
  · exact Path.ground (π i) (A i) (surj i) (simple i) (roots i)
  rw [copy]
  exact (Binary.distance_map_le _ _ (Replication.read ℚ (π i))).trans (dist i)

end GroupOptimization.GeneralDeltaIP.Gain.Reading
