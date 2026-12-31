import GeneralDeltaChallenges.CyclicTest
import GeneralDeltaIP.RepairTable.Results

/-! # Reading an edit and retaining all columns of a forbidden pattern -/

namespace GroupOptimization.GeneralDeltaIP.CyclicTest

open Function PairRepair

theorem selectEdit : SelectEdit := by
  intro I J L _ _ _ f g p r bound
  have diff : select f p - select g p = readCols p ∘ (f - g) :=
    funext fun i ↦ (map_sub (readCols p) (f i) (g i)).symm
  rw [Laminar.edit, diff, ← map_rows]
  exact (Submodule.finrank_map_le _ _).trans bound

theorem keepTriples : KeepTriples := by
  rintro I J _ _ f t ⟨u, v, T, B, rowsInj, colsInj, diag, upper, lower⟩
  refine ⟨Set.range (uncurry v), ?_, ?_⟩
  · rw [Set.ncard_range_of_injective colsInj, Nat.card_prod, Nat.card_fin, Nat.card_fin,
      mul_comm]
  intro L _ p sub
  have hit (i : Fin t) (b : Fin 3) : ∃ l, p l = v i b := sub ⟨(i,b), rfl⟩
  choose w eq using hit
  have read (j : J) (i : Fin t) (b : Fin 3) : select f p j (w i b) = f j (v i b) :=
    congrArg (f j) (eq i b)
  refine ⟨u, w, T, B, rowsInj, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ same
    apply colsInj
    exact (eq i a).symm.trans ((congrArg p same).trans (eq j b))
  · exact fun i a b ↦ (read _ _ _).trans (diag i a b)
  · exact fun i j lt a b ↦ (read _ _ _).trans (upper i j lt a b)
  exact fun i j lt a b ↦ (read _ _ _).trans (lower i j lt a b)

end GroupOptimization.GeneralDeltaIP.CyclicTest
