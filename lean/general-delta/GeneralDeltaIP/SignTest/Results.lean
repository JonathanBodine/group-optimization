import GeneralDeltaChallenges.SignCode
import GroupOptimization.GroupConstrainedIP.TestingTotalUnimodularity
import TrimodularIP.SearchCode.Compose

/-! # Running the total unimodularity test from Paper II -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program

theorem testTU {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (width : Binary src (fun i ↦ .idx (n i)))
    (mat : Binary src (fun i ↦ .integerMatrix (A i))) :
    Binary src (fun i ↦ .bit (decide (A i).IsTotallyUnimodular)) := by
  obtain ⟨_,_,_,run⟩ := testingTotalUnimodularity
  have rows : Certificates.Act (binaryEnv src) (fun i ↦ .idx (r i)) :=
    Certificates.Act.len mat
  have bound := (indexBound rows).add (indexBound width)
  obtain ⟨z,code,hs⟩ := subroutine (width.pair mat) bound fun i ↦ run (A i)
  apply actCongr code
  intro i
  obtain ⟨b,hb,ok⟩ := hs i
  rw [hb]
  exact congrArg Value.bit (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact ok))

end GroupOptimization.GeneralDeltaIP.SignTable
