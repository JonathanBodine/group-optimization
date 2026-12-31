import GeneralDeltaChallenges.GridExchange
import GeneralDeltaIP.GridOrder.Results
import GeneralDeltaIP.TangleClosure.Cut

/-! # Lifting cuts and retaining fully linked labels on the unchanged side -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Module Binary

variable {K X X' Y Z : Type} [Field K]

private theorem localized_univ (A : Trace.Side K X Z) : localized A Set.univ = ⊤ := by
  have le : A.space ≤ LinearMap.ker (restrictCoords K (Set.univ : Set X)ᶜ) := by
    intro x _
    exact LinearMap.mem_ker.mpr (funext fun i ↦ (i.property (Set.mem_univ _)).elim)
  rw [localized,inf_eq_left.mpr le,A.onto]

/-- When the private order exceeds the trace dimension, putting the entire
replaced side on the complement costs no more than the original cut. -/
private theorem choose_shore [Fintype X] [Fintype X'] [Fintype Z]
    (A : Trace.Side K X Z) (A' : Trace.Side K X' Z) (B : Trace.Side K Y Z)
    (data : cutData A' ⊆ cutData A) (P' : Set X') (Q : Set Y) :
    ∃ P : Set X, cutOrder A.privateSpace P + interaction A' B P' Q +
        interaction A' B P'ᶜ Qᶜ ≤
      cutOrder A'.privateSpace P' + interaction A B P Q + interaction A B Pᶜ Qᶜ := by
  by_cases low : cutOrder A'.privateSpace P' ≤ Nat.card Z
  · let i : Fin (Nat.card Z + 1) := ⟨_,Nat.lt_succ_of_le low⟩
    have mem : (↑(localized A' P'),↑(localized A' P'ᶜ),i) ∈ cutData A' :=
      ⟨P',rfl,rfl,rfl⟩
    obtain ⟨P,left,right,rank⟩ := data mem
    have a : localized A P = localized A' P' := SetLike.coe_injective left
    have b : localized A Pᶜ = localized A' P'ᶜ := SetLike.coe_injective right
    change cutOrder A.privateSpace P = cutOrder A'.privateSpace P' at rank
    refine ⟨P,?_⟩
    unfold interaction
    rw [rank, a, b]
  have cap : interaction A' B P' Q ≤ Nat.card Z := by
    rw [Nat.card_eq_fintype_card,← finrank_pi (R := K)]
    exact Submodule.finrank_le _
  have gain : interaction A' B P'ᶜ Qᶜ ≤ interaction A B (∅ : Set X)ᶜ Qᶜ := by
    unfold interaction
    rw [Set.compl_empty,localized_univ,top_inf_eq]
    exact Submodule.finrank_mono inf_le_right
  refine ⟨∅,?_⟩
  rw [cutOrder_empty]
  omega

theorem liftCut : LiftCut := by
  intro K X X' Y Z _ _ _ _ _ A A' B data S'
  let P' := Sum.inl ⁻¹' S'
  let Q := Sum.inr ⁻¹' S'
  obtain ⟨P,bound⟩ := choose_shore A A' B data P' Q
  let S : Set (X ⊕ Y) := {x | Sum.elim (· ∈ P) (· ∈ Q) x}
  have left : Sum.inl ⁻¹' S = P := rfl
  have right : Sum.inr ⁻¹' S = Q := rfl
  refine ⟨S,right,?_⟩
  have old := boundaryOrder A B S
  have new := boundaryOrder A' B S'
  dsimp only at old new
  rw [left,right] at old
  unfold P' Q at *
  omega

private theorem terminal_count (T : Set Y) (S : Set (X ⊕ Y)) :
    Nat.card ↥(Sum.inr '' T ∩ S) = Nat.card ↥(T ∩ (Sum.inr ⁻¹' S)) ∧
    Nat.card ↥(Sum.inr '' T \ S) = Nat.card ↥(T \ (Sum.inr ⁻¹' S)) := by
  have a : Sum.inr '' T ∩ S = Sum.inr '' (T ∩ (Sum.inr ⁻¹' S)) := by
    ext z
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hit⟩
      exact ⟨y,⟨hy,hit⟩,rfl⟩
    rintro ⟨y,⟨hy,hit⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,hit⟩
  have b : Sum.inr '' T \ S = Sum.inr '' (T \ (Sum.inr ⁻¹' S)) := by
    ext z
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hit⟩
      exact ⟨y,⟨hy,hit⟩,rfl⟩
    rintro ⟨y,⟨hy,hit⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,hit⟩
  simp only [Nat.card_coe_set_eq,a,b,Set.ncard_image_of_injective _ Sum.inr_injective,
    and_self]

theorem liftLinks : LiftLinks := by
  intro K X X' Y Z _ _ _ _ _ A A' B T data linked S'
  obtain ⟨S,same,bound⟩ := liftCut A A' B data S'
  have h := (linked S).trans bound
  rw [(terminal_count T S).1,(terminal_count T S).2,same] at h
  rwa [(terminal_count T S').1,(terminal_count T S').2]

end GroupOptimization.GeneralDeltaIP.Grid
