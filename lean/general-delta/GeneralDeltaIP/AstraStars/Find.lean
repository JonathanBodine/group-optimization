import GeneralDeltaIP.AstraStars.Merge
import GeneralDeltaIP.AstraStars.Sweep
import GeneralDeltaIP.ActualProgram.Results

/-! # The variable-length sweeps and linear comparison on the machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision Actual
open scoped Classical


open StarCode

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {B T : ∀ i, Finset (Fin (m i))} {e : ∀ i, Fin (N i)}


theorem sweepCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (avoid : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ .mask (sweep (H i) (a i) (z i) (B i) (m i))) := by
  let state := fun i ↦ sweep (H i) (a i) (z i) (B i)
  have store : Storage E m (fun i t ↦ .mask (state i t)) (fun _ _ _ ↦ True) :=
    Storage.masks src.fst.idx_time
  have init : SP E (fun i ↦ .mask (state i 0)) := src.fst.empty
  refine src.fst.fold init store fun _ l _ current ↦ ?_
  exact stepCode (T := fun i : Machine.Steps m ↦ state i.1 i.2.val) current
    (failuresCode (src.pull l) (avoid.pull l) current)

theorem sequenceCode (src : SP E (fun i ↦ pack (H i) (a i) (z i))) (h : ℕ) :
    let A := fun i ↦ sequence (H i) (a i) (z i) (m i) h
    SP E (fun i ↦ .mask (removed (A i))) ∧ ∀ j : Fin h, SP E (fun i ↦ .mask (A i j)) := by
  induction h with
  | zero =>
    refine ⟨src.fst.empty.congr fun i ↦ ?_,fun j ↦ Fin.elim0 j⟩
    simp [removed]
  | succ h ih =>
    obtain ⟨old,each⟩ := ih
    have new := sweepCode src old
    refine ⟨(unionCode new old).congr fun i ↦ ?_,?_⟩
    · simp only [StarCode.sequence,removed_cons]
    intro j
    cases j using Fin.cases with
    | zero => exact new
    | succ j => exact each j



structure Preliminary {N m : ℕ} (L : Submodule ℚ (Fin N → ℚ))
    (a z : Fin N → Fin m) (A : Matrix (Fin N) (Fin m) ℤ) : Prop where
  simple : ∀ e, Simple (A e)
  near : distance L (readings ℚ A) ≤ 100000 * beta L a z
  gap : Defect A (100009 * beta L a z)
  shape : ∃ S : Finset (Fin m), ∀ e v, A e v ≠ 0 ↔ v ∉ S ∧ e ∈ StarRepair.star a z v

theorem find [∀ i, Nonempty (Fin (m i))]
    (src : SP E (fun i ↦ pack (H i) (a i) (z i))) :
    ∃ A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ,
      SP E (fun i ↦ raw (A i)) ∧ ∀ i, Preliminary (Cap.rowSpace (H i)) (a i) (z i) (A i) := by
  let S := fun i ↦ StarCode.sequence (H i) (a i) (z i) (m i) 4
  let X := fun i ↦ StarCode.charts (H i) (a i) (z i) (S i)
  have atlas (i : Ω) : Atlas (Cap.rowSpace (H i)) (a i) (z i) (S i) (X i) (2 * beta (Cap.rowSpace (H i)) (a i) (z i)) :=
    charts_linear (H i) (a i) (z i) 4
  obtain ⟨all,masks⟩ := sequenceCode src 4
  have charts := fun j ↦ chartCode src (masks j) all
  obtain ⟨T,P,known,edges,sector⟩ := ForestCode.sectorCode src masks (fun i ↦ (atlas i).apart)
  let M := fun i ↦ ForestCode.stitch (a i) (z i) (S i) (X i) (T i) (P i)
  have compiled : SP E (fun i ↦ StarCode.makeChart (M i)) :=
    ForestCode.stitchCode src masks charts known edges
  have result (i) := stitch_linear (a i) (z i) (Cap.rowSpace (H i))
    (atlas i) (sector i)
  choose A simple hit space err col using fun i ↦
    realize (a i) (z i) (removed (S i)) (M i) (result i).1
  refine ⟨A,?_,?_⟩
  · have columns : SP E (fun i ↦ .mat (overQ (A i))ᵀ) := by
      refine compiled.congr fun i ↦ ?_
      rw [← col i]
      rfl
    exact src.fst.both (columns.transposed src.snd.snd.fst.len)
  intro i
  have near : distance (Cap.rowSpace (H i)) (readings ℚ (A i)) ≤ 100000 * beta (Cap.rowSpace (H i)) (a i) (z i) := by
    rw [space i]
    exact (result i).2

  have cmp := (distance_triangle (modTwo (Cap.rowSpace (H i))) (tension (ZMod 2) (a i) (z i))
    (readings (ZMod 2) (A i))).trans (Nat.add_le_add le_rfl ((distance_comm _ _).trans_le
      ((err i).trans (atlas i).total)))
  have gap := compareRanks _ _ le_rfl near cmp
  refine ⟨simple i,near,?_,removed (S i),hit i⟩
  intro Y
  refine (gap Y).trans (Nat.add_le_add_left ?_ _)
  unfold beta
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Stars
