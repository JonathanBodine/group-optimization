import GeneralDeltaIP.CoreNear.Erase
import GeneralDeltaIP.CoreNear.Minors
import GeneralDeltaIP.CoreOriented.Results
import GeneralDeltaIP.ColumnLoss.Results
import GeneralDeltaIP.SignedGuide.Direct

/-! # A short signed comparison when few rows are exceptional -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Core

open Finset Matrix Module Cap
open scoped Classical

variable {m n p : ℕ}

theorem subspace (A : Matrix (Fin m) (Fin n) ℤ) (s : Fin p → Fin n) :
    columns ℚ (A.submatrix id s) ≤ columns ℚ A := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨s i,rfl⟩

theorem dual_columns (A : Matrix (Fin m) (Fin n) ℤ) :
    space A = Binary.dual (columns ℚ A) := by
  rw [space,rowSpace,transpose_map,row_transpose]
  rfl

theorem near : Near := by
  intro D p I hi s scan
  obtain ⟨root,dim⟩ := selected _ (simple_clean I.A) _ scan
  have simple := simple_select (simple_clean I.A) scan.inj
  let A := (clean I.A).submatrix id s
  have rank : (overQ A).rank = p := readingRank (inverse A simple root).1 ℚ
  have cap : rho (space A) ≤ D := by
    rw [space,dual_rowSpace,transpose_map,rho_le_iff]
    exact atMost_ker A rank (fun f ↦ inherited I hi f s)
  refine ⟨space A,⟨cap,p,A,rfl,rfl,simple,root⟩,?_⟩
  rw [original,dual_columns,dual_columns,Binary.distance_dual]
  refine (Binary.distance_triangle _ (columns ℚ (clean I.A)) _).trans ?_
  rw [Binary.distance_comm (columns ℚ (clean I.A)),Binary.distance_of_le (subspace _ s),
    columns_rank,columns_rank,show ((clean I.A).submatrix id s |>.map (Int.castRingHom ℚ)).rank = p from rank]
  have dist := erase_distance ℚ I.A
  have drop := rank_loss (ZMod 2) I.A
  have loss := columnLoss I hi
  have bound := ((clean I.A).map (Int.castRingHom ℚ)).rank_le_card_width
  rw [Fintype.card_fin] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Core
