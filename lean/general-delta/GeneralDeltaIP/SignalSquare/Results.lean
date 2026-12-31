import GeneralDeltaChallenges.SignalCollect

/-! # A square restriction retaining all row information -/

namespace GroupOptimization.GeneralDeltaIP.Signal

open Relations Border Function Matrix Module Submodule
open scoped Classical

private theorem detects_iff {I J : Type} [Fintype I] (f : I → Bits J) :
    detects f ↔ LinearIndependent (ZMod 2) f := by
  have eq (x : Bits I) : evaluate f x = ∑ i, x i • f i := by
    funext j
    rw [Finset.sum_apply]
    rfl
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h x zero i
    exact congrFun (h x ((eq x).trans zero)) i
  intro h x zero
  exact funext (h x ((eq x).symm.trans zero))

theorem extractSquare : ExtractSquare := by
  intro I J _ _ f det
  let M := Matrix.of f
  have rows : LinearIndependent (ZMod 2) M.row := (detects_iff f).mp det
  obtain ⟨B,_,_,spans,cols⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) M.col) (Set.empty_subset Set.univ)
  rw [Set.image_univ] at spans
  have same : span (ZMod 2) (Set.range (M.col ∘ (Subtype.val : B → J))) =
      span (ZMod 2) (Set.range M.col) := by
    rw [Set.range_comp,Subtype.range_coe]
    exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr spans)
  have ind : LinearIndependent (ZMod 2) (M.col ∘ (Subtype.val : B → J)) := cols
  have card : Fintype.card I = Fintype.card B := by
    rw [← finrank_span_eq_card rows,← finrank_span_eq_card ind,same,
      ← M.rank_eq_finrank_span_cols,M.rank_eq_finrank_span_row]
  let e := Fintype.equivOfCardEq card
  let q := (Subtype.val : B → J) ∘ e
  let N := M.submatrix id q
  have full : LinearIndependent (ZMod 2) N.col := ind.comp e e.injective
  refine ⟨q,Subtype.val_injective.comp e.injective,(detects_iff N.row).mpr ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,
    ← N.rank_eq_finrank_span_row,N.rank_eq_finrank_span_cols,finrank_span_eq_card full]

theorem noSilent : NoSilent := by
  intro I J S T _ _ _ A validA det quiet
  obtain ⟨q,inj,detect⟩ := extractSquare A.entry det
  apply validA id q injective_id inj
  refine ⟨inferInstance,rfl,detect,?_⟩
  intro t
  obtain ⟨x,feed,zero⟩ := quiet t
  exact ⟨x,funext fun i ↦ congrFun feed (q i),zero⟩

end GroupOptimization.GeneralDeltaIP.Signal
