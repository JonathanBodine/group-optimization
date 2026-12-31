import GeneralDeltaChallenges.DetourValues
import GeneralDeltaIP.OddChart.Basic
import GeneralDeltaIP.Binary.Projection

/-! # A rational chart with its information coordinates in a prescribed set -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Matrix Binary Module Replication
open scoped Classical

namespace Observations

/-- Lift the rows of a chart for the projection. Separation ensures that the
unit readings recover the entire word, including the unobserved positions. -/
theorem chart {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (P : Set E)
    (sep : ∀ y ∈ L, (∀ i ∈ P, y i = 0) → y = 0) :
    ∃ (n : ℕ) (J : Fin n → E) (A : Matrix (Fin n) E ℚ),
      n ≤ finrank ℚ L ∧ (∀ i, J i ∈ P) ∧ A.submatrix id J = 1 ∧ Display.space A = L ∧
      ∀ x ∈ L, x = ∑ i, x (J i) • A.row i := by
  let n := finrank ℚ (project L P)
  obtain ⟨j,B,one,space,_,inj,_⟩ := OddChart.choose (project L P) (n := n) rfl
  have lift (i : Fin n) : ∃ y ∈ L, restrictCoords ℚ P y = B.row i := by
    apply mem_project.mp
    rw [← space]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose rows mem eq using lift
  let A := Matrix.of rows
  let J : Fin n → E := fun i ↦ j i
  have entry (i k : Fin n) : A i (J k) = if i = k then 1 else 0 := by
    refine (congrFun (eq i) (j k)).trans ?_
    change B.submatrix id j i k = _
    rw [one,Matrix.one_apply]
  have recover (x : E → ℚ) (hx : x ∈ L) : x = ∑ i, x (J i) • A.row i := by
    apply sub_eq_zero.mp
    refine sep _ (L.sub_mem hx (L.sum_mem fun i _ ↦ L.smul_mem _ (mem i))) ?_
    intro e he
    suffices zero : restrictCoords ℚ P (x - ∑ i, x (J i) • A.row i) = 0 from
      congrFun zero ⟨e,he⟩
    apply inj (mem_project.mpr ⟨_,L.sub_mem hx (L.sum_mem fun i _ ↦
      L.smul_mem _ (mem i)),rfl⟩) (project L P).zero_mem
    funext k
    change x (J k) - (∑ i, x (J i) • A.row i) (J k) = 0
    simp [Finset.sum_apply,Matrix.row,entry]
  refine ⟨n,J,A,finrank_project_le L P,fun i ↦ (j i).property,?_,?_,recover⟩
  · ext i k
    exact (entry i k).trans (Matrix.one_apply.symm)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i
  intro x hx
  rw [recover x hx]
  exact (Display.space A).sum_mem fun i _ ↦
    (Display.space A).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

end Observations

end GroupOptimization.GeneralDeltaIP.Detour
