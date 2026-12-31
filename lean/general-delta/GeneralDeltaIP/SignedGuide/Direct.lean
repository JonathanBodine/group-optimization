import GeneralDeltaIP.SignedGuide.Results
import GeneralDeltaIP.Reduction.Structural

/-! # Using the original inequality matrix as the signed comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

theorem original (I : Instance) : I.kernel = space I.A := by
  rw [space,dual_rowSpace,transpose_map]
  rfl

theorem directly (D : ℕ) (pos : 0 < D) :
    SolvesOn fun I ↦ I.Promised D ∧ (∀ e, Simple (I.A e)) ∧ grounded I.A := by
  obtain ⟨q,d,e,run⟩ := signedGuide D D 0 pos
  apply Program.finish
  intro Ω E I arg h
  have dim := (indexBound arg.fst.len).add (indexBound arg.snd.snd.len)
  have data : Act E (fun i ↦ raw (I i).A) := arg.snd.snd.len.pair arg.fst
  refine subroutine (arg.pair data) dim fun i ↦ run _ _ (h i).1 ?_
  refine ⟨(I i).kernel,⟨rho_le_iff.mpr ((h i).1.kernel _),_,(I i).A,rfl,original _,
    (h i).2.1,(h i).2.2⟩,?_⟩
  simp

theorem signedIP : SignedIP := by
  intro D pos
  obtain ⟨q,d,e,run⟩ := directly D pos
  exact ⟨q,d,e,fun I hi simple root ↦ run I ⟨hi,simple,root⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading
