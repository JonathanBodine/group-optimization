import GeneralDeltaChallenges.ShoreProcess
import GeneralDeltaIP.FabricCover.Results
import GeneralDeltaIP.ShoreSupply.Results

/-! # Finding the signed space without knowing the orientation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates

private theorem up {n a b : ℕ} {S : Family n} {L : Rational n}
    (ab : a ≤ b) (h : covering L S a) : covering L S b :=
  let ⟨W,d,gr⟩ := h
  ⟨W,d.trans ab,gr⟩

theorem structureCode : Structure := by
  intro t Ω src z n L _ _ data ok
  choose r a b k H A S home u pos eq tu tree own scoreBound ready input using ok
  have arg := (bitData_iff.mp data).congr input
  let P i := district (S i) (home i) (u i)
  have masksCode : Binary src (fun i ↦ masks (P i)) := by
    refine Binary.map arg.fst.fst arg fun _ h ↦ ?_
    exact districtCode (S := S) (home := home) (u := u) own
      h.fst.snd.fst h.snd.snd.fst h.snd.snd.snd
  have cover (i) : Partition (P i) ∧ Promising (Cap.rowSpace (H i)) (P i) ∧
      Cap.rho (Cap.rowSpace (H i)) ≤ t ∧ twoSided (Cap.rowSpace (H i)) (P i) (t+5) := by
    rw [← eq]
    obtain ⟨part,pro⟩ := supply (tree i).1 (ready i) (Fabric.marked (tree i) (own i) (u i))
    have h := scoreBound i
    unfold score at h
    have dist := distance_le_codimSum (modTwo (L i)) (Binary.rowSpace (A i))
    refine ⟨part,pro,by omega,?_⟩
    exact (Fabric.cover (tree i) (own i) (ready i)).imp (up (by omega)) (up (by omega))
  have run := both t (t+5) (S := P) (H := H)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr masksCode) cover
  exact bitRun_iff.mpr ((bitRun_iff.mp run).mono fun i _ h ↦ by rw [eq]; exact h)

end GroupOptimization.GeneralDeltaIP.Shore
