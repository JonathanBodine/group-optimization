import GeneralDeltaChallenges.RepairMatrix
import GeneralDeltaIP.RepairConverse.Results

/-! # Matrix representatives for corrections in a common row space -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Matrix Module Relations
open scoped Classical

/-- A common correction space can be taken to be the row span of the
difference between the original and the edited matrices. -/
private theorem byRows {I J : Type} [Fintype I] [Fintype J] (A : Matrix J I (ZMod 2)) (k : ℕ) :
    matrixCost A k ↔ ∃ F : Space I, finrank (ZMod 2) F ≤ k ∧
      ∀ i, ∃ e ∈ F, wt (A i - e) ≤ 2 := by
  constructor
  · rintro ⟨B, rank, small⟩
    rw [rank_eq_finrank_span_row] at rank
    refine ⟨_, rank, fun i ↦ ⟨A i - B i, Submodule.subset_span ⟨i, rfl⟩, ?_⟩⟩
    rw [sub_sub_cancel]
    exact small i
  rintro ⟨F, dim, edit⟩
  choose e mem small using edit
  let B := Matrix.of (fun i ↦ A i - e i)
  refine ⟨B, ?_, small⟩
  rw [rank_eq_finrank_span_row]
  apply le_trans _ dim
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change A i - (A i - e i) ∈ F
  rw [sub_sub_cancel]
  exact mem i

theorem matrixEdit : MatrixEdit := by
  intro I J _ _ f D k
  rw [byRows]
  constructor
  · rintro ⟨F, dim, edit⟩
    exact ⟨F, dim, fun i ↦ edit i i.property⟩
  rintro ⟨F, dim, edit⟩
  exact ⟨F, dim, fun i hi ↦ edit ⟨i, hi⟩⟩

theorem matrixTables : MatrixTables := by
  intro E M _ _ T k
  constructor
  · rintro cost B A ⟨sub, base, table⟩
    obtain ⟨F, dim, edit⟩ := cost B sub base
    refine (byRows A k).mpr ⟨F, dim, ?_⟩
    intro i
    obtain ⟨x, hx, unit⟩ := (onUnits T B).mp base.2 i i.property
    rw [table i x ⟨hx, unit⟩]
    exact edit i i.property x ⟨hx, unit⟩
  intro all B sub base
  choose f mem unit using fun i : B ↦ (onUnits T B).mp base.2 i i.property
  let A := Matrix.of (fun i : B ↦ marks E M (f i))
  have table : OutputTable T B A := by
    refine ⟨sub, base, ?_⟩
    intro i x rel
    have eq := base.1.agree (mem i) rel.1 (fun j hj ↦ (unit i j hj).trans (rel.2 j hj).symm)
    exact congrArg (marks E M) eq
  obtain ⟨F, dim, edit⟩ := (byRows A k).mp (all B A table)
  refine ⟨F, dim, ?_⟩
  intro i hi x rel
  rw [← table.2.2 ⟨i, hi⟩ x rel]
  exact edit ⟨i, hi⟩

theorem fourTimes : FourTimes := by
  intro E M _ _ T n lim
  exact (matrixTables T (4*n)).mp (tableConverse T n lim)

end GroupOptimization.GeneralDeltaIP.PairRepair
