import GeneralDeltaIP.Paper5.Rare

/-! # Detecting many simultaneously nonzero rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

open Module Matrix
variable {V J K : Type} [Fintype V] [DecidableEq V] [Field K] {d k t : ℕ}

theorem activeCover (A : Matrix V V K) (B : Finset (Finset V)) (U : Finset V)
    (dense : 2 ^ Fintype.card V ≤ 2 ^ d * B.card)
    (rare : ∀ i ∈ U, 2*(d+2)*(B.filter (active (A i))).card ≤ B.card)
    (all : ∀ i ∈ U, ∃ X ∈ B, active (A i) X)
    (sparse : ∀ X ∈ B, (univ.filter fun i ↦ active (A i) X).card ≤ t) :
    U.card ≤ (d+1)*t := by
  let M := A.submatrix (Subtype.val : U → V) id
  have r : M.rank ≤ d + 1 := rareRank M B dense (fun i ↦ rare i.val i.property)
  let N : Matrix V B K := Matrix.of fun v X ↦ if v ∈ X.val then 1 else 0
  have hit (i : U) (X : B) : (M * N) i X ≠ 0 ↔ active (A i.val) X.val := by
    rw [Matrix.mul_apply]
    simp [M,N,mul_ite,active,← sum_filter]
  have small (X : B) : (univ.filter (fun i ↦ (M*N) i X ≠ 0)).card ≤ t := by
    refine le_trans ?_ (sparse X.val X.property)
    apply card_le_card_of_injOn (Subtype.val : U → V) _ Subtype.val_injective.injOn
    exact fun i hi ↦ mem_filter.mpr ⟨mem_univ _,(hit i X).mp (mem_filter.mp hi).2⟩
  have full (i : U) : ∃ X, (M*N) i X ≠ 0 := by
    obtain ⟨X,hX,on'⟩ := all i.val i.property
    exact ⟨⟨X,hX⟩,(hit _ _).mpr on'⟩
  rw [← Fintype.card_coe]
  exact (columnCover _ small full).trans (Nat.mul_le_mul_right _ ((rank_mul_le_left M N).trans r))

theorem inactiveCover (A : Matrix V V K) (B : Finset (Finset V)) (U : Finset V)
    (dense : 2 ^ Fintype.card V ≤ 2 ^ d * B.card) (diag : ∀ i, A i i ≠ 0)
    (zero : ∀ i ∈ U, ∀ X ∈ B, ¬active (A i) X)
    (short : ∀ i ∈ U, (univ.filter (fun v ↦ A i v ≠ 0)).card ≤ 2*d) :
    U.card ≤ (d+1)*(2*d) := by
  let M := A.submatrix (Subtype.val : U → V) id
  have r : M.rank ≤ d+1 := by
    apply rareRank M B dense
    intro i
    have e : B.filter (active (M i)) = ∅ :=
      filter_eq_empty_iff.mpr (fun X hx ↦ zero i i.property X hx)
    simp [e]
  let P := M.submatrix id (Subtype.val : U → V)
  have small (i : U) : (univ.filter (fun j ↦ Pᵀ j i ≠ 0)).card ≤ 2*d := by
    refine le_trans ?_ (short i.val i.property)
    apply card_le_card_of_injOn (Subtype.val : U → V) _ Subtype.val_injective.injOn
    exact fun j hj ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  rw [← Fintype.card_coe]
  apply (columnCover Pᵀ small (fun i ↦ ⟨i,diag i.val⟩)).trans
  rw [rank_transpose]
  exact Nat.mul_le_mul_right _ ((rank_submatrix_le M _ _).trans r)

end GroupOptimization.GeneralDeltaIP.Paper.S5
