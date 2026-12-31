import GeneralDeltaIP.StarMachine.Step
import GeneralDeltaIP.StarFailureCode.Results

/-! # Constantly many sweeps with an expanding protected set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {B T : ∀ i, Finset (Fin (m i))} {e : ∀ i, Fin (N i)}

theorem sweepCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (B i))) (c : ℕ) :
    SP E (fun i ↦ .mask (sweep (H i) (a i) (z i) (B i) c)) := by
  induction c with
  | zero => exact src.fst.empty
  | succ c ih => exact stepCode ih (failuresCode src avoid ih)

theorem removed_cons {m h : ℕ} (T : Finset (Fin m)) (A : Fin h → Finset (Fin m)) :
    removed (Fin.cons T A) = T ∪ removed A := by
  ext v
  simp only [removed,mem_biUnion,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ j => exact Or.inr ⟨j,hi⟩
  rintro (ht|⟨j,hj⟩)
  · exact ⟨0,ht⟩
  exact ⟨j.succ,hj⟩

theorem sequenceCode (src : SP E (fun i ↦ pack (H i) (a i) (z i))) (c h : ℕ) :
    let A := fun i ↦ sequence (H i) (a i) (z i) c h
    SP E (fun i ↦ .mask (removed (A i))) ∧ ∀ j : Fin h, SP E (fun i ↦ .mask (A i j)) := by
  induction h with
  | zero =>
    refine ⟨src.fst.empty.congr fun i ↦ ?_,fun j ↦ Fin.elim0 j⟩
    simp [removed]
  | succ h ih =>
    obtain ⟨old,each⟩ := ih
    have new := sweepCode src old c
    refine ⟨(unionCode new old).congr fun i ↦ ?_,?_⟩
    · simp only [sequence,removed_cons]
    intro j
    cases j using Fin.cases with
    | zero => exact new
    | succ j => exact each j

end GroupOptimization.GeneralDeltaIP.StarCode
