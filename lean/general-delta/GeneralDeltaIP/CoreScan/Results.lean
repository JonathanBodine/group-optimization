import GeneralDeltaChallenges.SignedCore
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! # Selecting a column basis of the orientation

Scan the transpose of the orientation. The ordered indices of the
selected rows give the columns to copy from the original signed matrix.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Core

open Matrix IP.Greedy GroupSFM GroupSFM.Machine

private def maskOf {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :=
  scan (overQ (orient A)ᵀ) (List.finRange n) ∅

private theorem chosen {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Chosen A ((maskOf A).orderEmbOfFin rfl) := by
  let M := overQ (orient A)ᵀ
  let s := (maskOf A).orderEmbOfFin rfl
  obtain ⟨_,_,indep,spans⟩ := scan_spec M (List.finRange n) (S := ∅)
    (by rw [Finset.coe_empty]; exact linearIndepOn_empty ℚ M)
  have range : Set.range s = (maskOf A : Set (Fin n)) :=
    (maskOf A).range_orderEmbOfFin rfl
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

theorem scanCode {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ .integerMatrix (A i)))
    (ori : SP E (fun i ↦ .integerMatrix (orient (A i)))) :
    ∃ (p : Ω → ℕ) (s : ∀ i, Fin (p i) → Fin (n i)),
      (∀ i, Chosen (A i) (s i)) ∧ SP E (fun i ↦ raw ((A i).submatrix id (s i))) := by
  have source : SP E (fun i ↦ .mat (overQ (A i))) := data
  have oriented : SP E (fun i ↦ .mat (overQ (orient (A i)))) := ori
  have mask : SP E (fun i ↦ .mask (maskOf (A i))) :=
    (oriented.transposed size).greedyScan size.finRange size.empty
  let p := fun i ↦ (maskOf (A i)).card
  have order := mask.orderedIndices (r := p) fun _ ↦ rfl
  exact ⟨p,fun i ↦ (maskOf (A i)).orderEmbOfFin rfl,fun i ↦ chosen (A i),
    order.len.both (source.pickColumns order)⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Core
