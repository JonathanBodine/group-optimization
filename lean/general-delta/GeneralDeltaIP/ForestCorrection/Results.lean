import GeneralDeltaChallenges.ForestCorrection
import GeneralDeltaIP.StarSpan.InRows

/-! # Computing correction rows and testing their joint span -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine
open scoped Classical

private theorem span_rows {m : ℕ} (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m))
    (s : Fin m → ℚ) :
    correction T K s = Submodule.span ℚ (Set.range (corrections T K s)) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,ite_eq_left hv⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  rw [corrections]
  split
  · next h => exact Submodule.subset_span ⟨v,h,rfl⟩
  exact Submodule.zero_mem _

theorem correction_ok : Correction := by
  intro m T K s t
  have hit : Set.range (stacked T K s t).row =
      Set.range (corrections T K s) ∪ Set.range (corrections T K t) := by
    let a := corrections T K s
    let b := corrections T K t
    change Set.range (Fin.append a b) = Set.range a ∪ Set.range b
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      cases j using Fin.addCases with
      | left j => exact Or.inl ⟨j,(Fin.append_left ..).symm⟩
      | right j => exact Or.inr ⟨j,(Fin.append_right ..).symm⟩
    rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨j.castAdd m,Fin.append_left ..⟩
    exact ⟨j.natAdd m,Fin.append_right ..⟩
  rw [hit,Submodule.span_union,span_rows,span_rows]

private theorem rowsCode {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {K : ∀ i, Finset (Fin (m i))}
    {s : ∀ i, Fin (m i) → ℚ} (forest : Known E T) (mask : SP E (fun i ↦ .mask (K i)))
    (vec : SP E (fun i ↦ .rats (s i))) :
    SP E (fun i ↦ .vec (m i) fun v ↦ .rats (corrections (T i) (K i) (s i) v)) := by
  refine mask.len.vec fun _ l v ↦ ?_
  have row := (forest.paths.pull l).get (i := fun i ↦ i.2) v
  have used := (mask.pull l).mem v
  refine row.len.vector fun F k j ↦ ?_
  have inside := (used.pull k).conj ((row.pull k).mem j)
  refine (inside.ite ((vec.pull (k.trans l)).entry j) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases h : i.1.2 ∈ K i.1.1
  · by_cases p : i.2 ∈ (T i.1.1).P i.1.2 <;> simp [corrections,term,mark,h,p]
  simp [corrections,h]

theorem correctionCode : CorrectionCode := by
  intro Ω E m T K s t x forest mask left right arg
  have data : SP E (fun i ↦ .mat (stacked (T i) (K i) (s i) (t i))) :=
    Run.concat (U := fun i ↦ Fin (m i) → ℚ) (encode := fun _ ↦ Value.rats)
      (x := fun i ↦ corrections (T i) (K i) (s i))
      (y := fun i ↦ corrections (T i) (K i) (t i))
      (rowsCode forest mask left) (rowsCode forest mask right)
  exact (inRowsCode data arg).iff fun _ ↦ by rw [correction_ok]

end GroupOptimization.GeneralDeltaIP.ForestCode
