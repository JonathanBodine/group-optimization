import GeneralDeltaChallenges.MarkGraph
import GroupOptimization.Matroid.SeymourDecomp

/-! # From binary cut order to Seymour's exceptional-minor theorem

The projection rank is the rank of the same set of matroid columns.
Internal four-connectivity therefore excludes the separation induced by
an R12 minor. The size bound excludes R10 itself.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Classification

open Matrix Module Set BinaryMatroids GraphicMatroids
open scoped Classical

variable {ι : Type} [Fintype ι] {r : ℕ} {M : Matroid ι}
    {A : Matrix (Fin r) ι (ZMod 2)}

theorem projection_rank (rep : Represents A M) {S : Set ι} (hs : S ⊆ M.E) :
    BinaryMatroids.rank M S = finrank (ZMod 2)
      (Binary.project (Submodule.span (ZMod 2) (range A.row)) S) := by
  let D := A.submatrix id (Subtype.val : S → ι)
  rw [rank_columns rep hs,image_eq_range A.col S,Binary.project,Submodule.map_span,
    ← range_comp]
  change finrank (ZMod 2) (Submodule.span (ZMod 2) (range D.col)) =
    finrank (ZMod 2) (Submodule.span (ZMod 2) (range D.row))
  rw [← D.rank_eq_finrank_span_cols,← D.rank_eq_finrank_span_row]

theorem connectivity_eq (ground : M.E = univ) (rep : Represents A M) (S : Set ι) :
    connectivity M S =
      Binary.cutOrder (Submodule.span (ZMod 2) (range A.row)) S := by
  have all (X : Set ι) : X ⊆ M.E := by rw [ground]; exact subset_univ _
  rw [connectivity,ground,← compl_eq_univ_sdiff,projection_rank rep (all S),
    projection_rank rep (all Sᶜ),rank_columns rep (all univ),image_univ,
    ← A.rank_eq_finrank_span_cols,A.rank_eq_finrank_span_row]
  rfl

theorem three (ground : M.E = univ) (rep : Represents A M)
    (conn : InternalFour (Submodule.span (ZMod 2) (range A.row))) :
    KConnected 3 M := by
  rintro k hk S ⟨_,hs,ht,cut⟩
  have low := (conn.2 S).1
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at low
  rw [ground,← compl_eq_univ_sdiff] at ht
  rw [connectivity_eq ground rep] at cut
  omega

theorem no_ten (ground : M.E = univ) (large : 11 ≤ Fintype.card ι) :
    ¬ Decomposition.IsR10Copy M := by
  rintro ⟨R,l,hR,rfl⟩
  have size := congrArg Set.ncard ground
  rw [Matroid.mapEmbedding_ground_eq,hR.1,image_univ,ncard_range_of_injective l.injective,
    Nat.card_fin,ncard_univ,Nat.card_eq_fintype_card] at size
  omega

theorem alternatives (ground : M.E = univ) (rep : Represents A M)
    (reg : BinaryMatroids.Regular M)
    (conn : InternalFour (Submodule.span (ZMod 2) (range A.row)))
    (large : 11 ≤ Fintype.card ι) : Graphic M ∨ Cographic M := by
  have hc := three ground rep conn
  by_contra! h
  obtain ⟨R,l,hR,minor⟩ :=
    Decomposition.main.1 ι M reg hc h.1 h.2 (no_ten ground large)
  obtain ⟨S,sep,hs,ht,_⟩ := SporadicMatroids.main.2 ι M R l reg hc hR minor
  rw [ground,← compl_eq_univ_sdiff] at ht
  have low := (conn.2 S).2
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at low
  have cut := sep.2
  rw [connectivity_eq ground rep] at cut
  have := low hs ht
  omega

end GroupOptimization.GeneralDeltaIP.Mark.Classification
