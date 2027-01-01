import GeneralDeltaChallenges.Paper2TURecognition
import GeneralDeltaIP.SignFinish.Results
import GroupOptimization.TU.TreePathRecognition

/-! # Signing and recognition on all matrix sizes -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Polyhedra TreePaths

private theorem reduction_zero {r s : ℕ} {A : Mat ℤ r s} (tu : TotallyUnimodular A)
    (i : Fin r) (j : Fin s) :
    A.map (Int.castRingHom (ZMod 2)) i j = 0 ↔ A i j = 0 := by
  have h := (Polyhedra.sign_iff_abs_le _).mp (tu.apply i j)
  rw [abs_le] at h
  have e : A i j = 0 ∨ A i j = 1 ∨ A i j = -1 := by omega
  rcases e with e | e | e <;> simp [e]

theorem uniqueTUSigning : UniqueTUSigning := by
  intro r s A B ha hb e
  refine Polyhedra.uniqueSigning r s A B ha hb fun i j ↦ ?_
  rw [← reduction_zero ha, ← reduction_zero hb, e]

theorem signedTreePaths : SignedTreePaths := by
  obtain ⟨p,q,_,b,_,C,d,_,_,_,run⟩ := TreePaths.main
  refine ⟨b,C,d,?_⟩
  intro r s M tern
  obtain ⟨_,t,mid,u,halt,_,_,_,phase,_,result⟩ := run r s M tern
  refine ⟨_,result,?_⟩
  have reject (e : halt.result = rejected) :
      PathAnswer M (publicResult halt.result t u) :=
    Or.inl ⟨phase.1 e, _, ite_eq_left e⟩
  obtain ⟨_,support|⟨T,P,_,_,_,_,_,_,_,agree|conflict⟩⟩ := phase.2
  · exact reject support.2.2.2.2
  · obtain ⟨x,y,_,tree,paths,out⟩ := agree
    refine Or.inr ⟨reorient T x,reorient P y,tree,paths,?_⟩
    simp [publicResult,out,rejected]
  · exact reject conflict.2

theorem camionAndNetwork : CamionAndNetwork :=
  ⟨⟨SignTable.program, SignTable.signing, uniqueTUSigning⟩, signedTreePaths⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2
