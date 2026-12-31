import GeneralDeltaChallenges.ActualCode
import GeneralDeltaIP.CoreScreen.Results
import GeneralDeltaIP.CoreOriented.Results
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! # Scanning the retained columns and returning their original indices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix IP.Greedy GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

private def basisMask {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) :=
  scan (overQ (Core.orient A)ᵀ) (List.finRange m) ∅

private theorem chosen {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) :
    Core.Chosen A (slots (basisMask A)) := by
  let M := overQ (Core.orient A)ᵀ
  let s := (basisMask A).orderEmbOfFin rfl
  obtain ⟨_,_,indep,spans⟩ := scan_spec M (List.finRange m) (S := ∅)
    (by rw [Finset.coe_empty]; exact linearIndepOn_empty ℚ M)
  have range : Set.range s = (basisMask A : Set (Fin m)) :=
    (basisMask A).range_orderEmbOfFin rfl
  refine ⟨s.injective,?_,?_⟩
  · change LinearIndependent ℚ (M.row ∘ s)
    rw [← linearIndepOn_range_iff s.injective,range]
    exact indep
  change Submodule.span ℚ (Set.range (M.row ∘ s)) = Submodule.span ℚ (Set.range M.row)
  rw [Set.range_comp,range]
  apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact spans i (List.mem_finRange i)

theorem selectCode {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ} {S : ∀ i, Finset (Fin (m i))}
    (size : SP E (fun i ↦ .idx (m i)))
    (data : SP E (fun i ↦ .integerMatrix (A i)))
    (mask : SP E (fun i ↦ .mask (S i)))
    (simple : ∀ i e, Simple (A i e)) :
    ∃ (p : Ω → ℕ) (s : ∀ i, Fin (p i) → Fin (S i).card),
      (∀ i, Core.Chosen (restrictTo (A i) (S i)) (s i)) ∧
        SP E (fun i ↦ answer (slots (S i) ∘ s i)
          ((A i).submatrix id (slots (S i) ∘ s i))) := by
  -- The mask already encodes the input width, even for a matrix with no rows.
  have _ := size
  let B := fun i ↦ restrictTo (A i) (S i)
  have source : SP E (fun i ↦ .mat (overQ (A i))) := data
  have original := mask.orderedIndices (r := fun i ↦ (S i).card) fun _ ↦ rfl
  have kept : SP E (fun i ↦ .integerMatrix (B i)) := source.pickColumns original
  have unchanged (i) : Core.clean (B i) = B i := by
    have ok : ∀ e, Simple (B i e) :=
      Core.simple_select (simple i) ((S i).orderEmbOfFin rfl).injective
    exact Matrix.ext fun e j ↦ ite_eq_left (ok e)
  have oriented : SP E (fun i ↦ .mat (overQ (Core.orient (B i)))) :=
    (Core.screenCode original.len kept).2.congr fun i ↦ by rw [unchanged]; rfl
  have scanMask : SP E (fun i ↦ .mask (basisMask (B i))) :=
    (oriented.transposed original.len).greedyScan original.len.finRange original.len.empty
  let p := fun i ↦ (basisMask (B i)).card
  let s := fun i ↦ slots (basisMask (B i))
  have order := scanMask.orderedIndices (r := p) fun _ ↦ rfl
  have ids : SP E (fun i ↦ .indices fun j ↦ (slots (S i) (s i j)).val) := by
    refine order.len.vec fun _ l j ↦ ?_
    exact (original.pull l).get (i := fun i ↦ s i.1 i.2)
      ((order.pull l).get (i := fun i ↦ i.2) j)
  exact ⟨p,s,fun i ↦ chosen (B i),ids.both (order.len.both (source.pickColumns ids))⟩

end GroupOptimization.GeneralDeltaIP.Actual
