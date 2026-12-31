import GeneralDeltaChallenges.GraphNearby
import GeneralDeltaIP.ActualChosen.Results
import GeneralDeltaIP.ActualScan.Results
import GeneralDeltaIP.ActualSearch.Results
import GeneralDeltaIP.CoreNear.Results

/-! # Selecting the signed comparison for the slack kernel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading Actual Subdivision StarRepair
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

theorem toGuide : ToGuide := by
  intro D k p h I a z A pre s sel
  have ok := selectionSound (d := 0) A _ ∅ pre.simple pre.near pre.gap
    (fun _ h ↦ h.elim) s sel
  simp only [zero_mul,add_zero] at ok
  let Y := A.submatrix id s
  have cap : rho (space Y) ≤ 2 ^ defectBound D k := by
    rw [Core.dual_columns,rho_dual]
    exact ok.cap
  refine ⟨space Y,⟨cap,h,Y,rfl,rfl,ok.simple,ok.root⟩,?_⟩
  rw [original,Core.dual_columns,Core.dual_columns,distance_dual]
  exact ok.near

theorem transposeRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Cap.rowSpace Aᵀ = readings ℚ A := by
  rw [Cap.rowSpace,Matrix.transpose_map,Matrix.row_transpose]
  rfl

theorem capInput {D : ℕ} (I : Instance) (hi : I.Promised D) :
    rho (Cap.rowSpace I.Aᵀ) ≤ D := by
  have h := rho_le_iff.mpr (hi.kernel I)
  rw [original,space,rho_dual] at h
  exact h

theorem toGuideCode : ToGuideCode := by
  intro D k Ω E I p ne a z data size first last prom cmp
  have mat : SP E (fun i ↦ .mat (overQ (I i).A)) := data.fst
  have tr : SP E (fun i ↦ .integerMatrix (I i).Aᵀ) := by
    refine (mat.transposed data.snd.snd.len).congr fun i ↦ ?_
    change Value.mat (overQ (I i).A)ᵀ = Value.mat (overQ (I i).Aᵀ)
    rw [overQ,overQ,Matrix.transpose_map]
  have pack : SP E (fun i ↦ StarCode.pack (I i).Aᵀ (a i) (z i)) :=
    size.both (tr.both (first.both last))
  obtain ⟨A,rawA,pre⟩ := findSigned D k pack (fun i ↦ capInput _ (prom i))
    (fun i ↦ by rw [transposeRows]; exact cmp i)
  have all : SP E (fun i ↦ .mask (keep (A i) ∅)) := by
    refine size.mask fun F _ _ ↦ ?_
    exact ((Run.zeroQ F).eqQ (Run.zeroQ F)).iff (fun _ ↦ by simp [keep])
  obtain ⟨h,s,sel,out⟩ := selectCode size rawA.snd all (fun i ↦ (pre i).simple)
  refine ⟨_,out.snd,fun i ↦ toGuide (I i) (a i) (z i) (A i) ?_ _
    (chosenKeeps _ _ _ (pre i).simple (sel i))⟩
  rw [← transposeRows]
  exact pre i

end GroupOptimization.GeneralDeltaIP.GraphGuide
