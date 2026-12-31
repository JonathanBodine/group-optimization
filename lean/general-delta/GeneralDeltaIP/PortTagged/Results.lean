import GeneralDeltaIP.PortTagged.Basic
import GeneralDeltaIP.PortChart.Results
import GeneralDeltaIP.PortTabulate.Proof
import GeneralDeltaIP.PortExtra.Results

/-! # Turning a regular marked extension into the two integral readers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open BinaryCode Replication

theorem makeTable_ok : MakeTable := makeTable_ok_of extra_ok

theorem canonical : Canonical := by
  intro q p n A B h
  obtain ⟨le,dim⟩ := taggedRank _ _ h
  obtain ⟨valid,spans⟩ := makeTable_ok A B le dim
  exact ⟨valid,spans,supported_table _ _ _ spans h⟩

private theorem represent {n : ℕ} (U : Space (Fin n)) : ∃ r, ∃ A : Data r n, space A = U := by
  let e := (Fintype.equivFin U).symm
  refine ⟨_,Matrix.of (fun i ↦ (e i).val),?_⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (e i).property
  intro u hu
  obtain ⟨i,h⟩ := e.surjective ⟨u,hu⟩
  exact Submodule.subset_span ⟨i,congrArg Subtype.val h⟩

private theorem pullback {E : Type} [Fintype E] {n r : ℕ} (d : E ≃ Fin n)
    (U V : Space E) (A : Table (Fin n) r Bin) (ok : A.valid)
    (maps : A.spans (copies U d.symm) (copies V d.symm)) :
    ∃ B : Table E r Bin, B.valid ∧ B.spans U V := by
  let B : Table E r Bin := ⟨A.T.submatrix id d,A.a ∘ d,A.b ∘ d⟩
  obtain ⟨⟨J,piv,zero,zero'⟩,first,second⟩ := ok
  have valid : B.valid := by
    refine ⟨⟨d.symm ∘ J,?_,?_,?_⟩,?_,?_⟩
    · ext i j
      change A.T i (d (d.symm (J j))) = _
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun M ↦ M i j) piv
    · simpa [B] using zero
    · simpa [B] using zero'
    · intro h
      have a := first (funext fun i ↦ by simpa [B] using congrFun h (d.symm i))
      simp [B,a]
    · intro h
      have b := second (funext fun i ↦ by simpa [B] using congrFun h (d.symm i))
      simp [B,b]
  have rename {s : ℕ} (X : Space E) (M : Data s n) (h : space M = copies X d.symm) :
      Submodule.span Bin (Set.range (M.submatrix id d).row) = X := by
    have back : copies (space M) d = X := by rw [h]; exact copies_leftInverse X d.symm_apply_apply
    rw [copies,space,Submodule.map_span,← Set.range_comp] at back
    exact back
  have mat : B.mat = A.mat.submatrix id d := by
    ext i j
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  exact ⟨B,valid,rename _ _ maps.1,by rw [mat]; exact rename _ _ maps.2⟩

theorem blockExists : BlockExists := by
  intro E _ Q P clean h
  let d := Fintype.equivFin E
  obtain ⟨q,A,ha⟩ := represent (copies (modTwo Q) d.symm)
  obtain ⟨p,B,hb⟩ := represent (copies (modTwo P) d.symm)
  obtain ⟨ok,span,_⟩ := canonical A B (by rw [ha,hb]; exact taggedCopies _ _ _ h)
  rw [ha,hb] at span
  obtain ⟨M,valid,spans⟩ := pullback d _ _ _ ok span
  exact ⟨_,obtainBoard M Q P valid (supported_table _ _ _ spans h) clean spans⟩

end GroupOptimization.GeneralDeltaIP.PortChart
