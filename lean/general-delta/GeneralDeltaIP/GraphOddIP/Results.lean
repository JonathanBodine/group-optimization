import GeneralDeltaIP.GraphOddIP.Active
import GeneralDeltaIP.SignedGuide.Results

/-! # Solving IP with boundedly many rows with three or more odd entries -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading Actual Subdivision StarRepair
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

private theorem emptyParity {D k : ℕ} (I : Instance) (zero : I.n = 0) :
    target D k I (raw I.A) := by
  have no (i : Fin I.n) : False := by have := i.isLt; omega
  let _ : IsEmpty (Fin I.n) := ⟨no⟩
  refine ⟨I.kernel,⟨?_,I.n,I.A,rfl,original _,?_,?_⟩,?_⟩
  · rw [original,space,rho_dual,Cap.rowSpace,Set.range_eq_empty,Submodule.span_empty,rho_bot]
    exact Nat.one_le_pow _ _ (by decide)
  · exact fun e ↦ .inl (funext fun i ↦ (no i).elim)
  · exact fun S neq ↦ (neq (eq_univ_of_forall fun i ↦ (no i).elim)).elim
  simp

theorem oddIP : OddIP := by
  intro D k pos
  let b := Nat.log 2 D + k
  obtain ⟨_,_,_,run⟩ := signedGuide D (2 ^ defectBound D b) (limit D b) pos
  apply Program.finish
  intro Ω E I arg h
  let C := fun i ↦ (I i).n = 0
  have proc : Computes E (fun i ↦ target D b (I i)) := by
    refine branchAct (C := C) arg.snd.snd.len.empty ?_ ?_
    · exact ⟨_,actOn (arg.snd.snd.len.pair arg.fst) C,fun i ↦ emptyParity (I i.val) i.property⟩
    exact fromParity (I := fun i : {i // ¬ C i} ↦ I i.val) (actOn arg (fun i ↦ ¬ C i))
      (fun i ↦ (h i.val).1) (fun i ↦ (h i.val).2) (fun i ↦ Nat.pos_of_ne_zero i.property)
  obtain ⟨z,data,ok⟩ := proc
  have dim := (indexBound arg.fst.len).add (indexBound arg.snd.snd.len)
  exact subroutine (arg.pair data) dim fun i ↦ run (I i) (z i) (h i).1 (ok i)

end GroupOptimization.GeneralDeltaIP.GraphGuide
