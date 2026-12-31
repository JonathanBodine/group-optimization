import GeneralDeltaIP.CoreFind.Active

/-! # Strongly polynomial IP for signed rows with bounded exceptions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Core

open Finset Matrix Module Cap
open scoped Classical

open GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program

private theorem empty {D k : ℕ} (I : Instance) (hi : I.Promised D) (zero : I.n = 0) :
    target D k I (raw I.A) := by
  have no (i : Fin I.n) : False := by have := i.isLt; omega
  refine ⟨I.kernel,⟨rho_le_iff.mpr (hi.kernel I),I.n,I.A,rfl,original _,?_,?_⟩,?_⟩
  · exact fun e ↦ .inl (funext fun i ↦ (no i).elim)
  · exact fun S neq ↦ (neq (eq_univ_of_forall fun i ↦ (no i).elim)).elim
  simp

theorem find : Find := by
  intro D k _
  let Ω := {I : Instance // I.Promised D ∧ (exceptions I.A).card ≤ k}
  let N := fun i : Ω ↦ i.val.m + i.val.n
  let src := fun i : Ω ↦ i.val.input
  have sw : Time N (fun i ↦ (src i).words) := Program.inputWords.pull (fun i : Ω ↦ i.val)
  let E := make N src sw
  have arg : Act E src := Act.arg _ rfl
  let C := fun i : Ω ↦ i.val.n = 0
  have proc : Computes E (fun i ↦ target D k i.val) := by
    refine branchAct (C := C) arg.snd.snd.len.empty ?_ ?_
    · exact ⟨_,actOn (arg.snd.snd.len.pair arg.fst) C,fun i ↦
        empty i.val.val i.val.property.1 i.property⟩
    exact active (I := fun i : {i // ¬ C i} ↦ i.val.val) (actOn arg (fun i ↦ ¬ C i))
      (fun i ↦ i.val.property.1) (fun i ↦ i.val.property.2)
      (fun i ↦ Nat.pos_of_ne_zero i.property)
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := sw)
    (accept := fun i ↦ target D k i.val) data ok
  exact ⟨q,d,e,fun I hi few ↦ run ⟨I,hi,few⟩⟩

theorem solve : Solve := by
  intro D k pos
  obtain ⟨_,_,_,generate⟩ := find D k pos
  obtain ⟨_,_,_,run⟩ := signedGuide D D (Nat.log 2 D + 2*k) pos
  apply Program.finish
  intro Ω E I arg h
  have dim := (indexBound arg.fst.len).add (indexBound arg.snd.snd.len)
  obtain ⟨z,data,ok⟩ := subroutine arg dim fun i ↦ generate (I i) (h i).1 (h i).2
  exact subroutine (arg.pair data) dim fun i ↦ run (I i) (z i) (h i).1 (ok i)

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Core
