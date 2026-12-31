import GeneralDeltaIP.PiecePartition.Results

/-! # Joint packing bounds for groups of pieces and blocks

Summing any group of pieces preserves the private equations. The
partition of the all-ones word ensures the sum is binary and disjoint
groups have combined load at most one. Thus every packing of nonempty
groups with zero export gives a packing of joint words.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

theorem pieceLimit : PieceLimit := by
  intro N h r c M P lim J _ x piece total A valid apart
  have nn (i) (j : J) : 0 ≤ x j i := (piece j).word.nn i
  have load (S : Finset J) (i) : ∑ j ∈ S, x j i ≤ 1 := by
    have eq : ∑ j, x j i = 1 := by rw [← Finset.sum_apply, total]; rfl
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ ↦ nn i j)).trans_eq eq
  let y (S : A) := ∑ j ∈ S.val, x j
  have joint (S : A) : Word M (y S) ∧ P *ᵥ y S = 0 ∧ y S ≠ 0 := by
    obtain ⟨⟨j, hj⟩, zero⟩ := valid S.val S.property
    unfold y
    refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
    · rw [Finset.sum_apply]
      have lo : 0 ≤ ∑ k ∈ S.val, x k i := sum_nonneg (fun k _ ↦ nn i k)
      have hi := load S.val i
      omega
    · rw [mulVec_sum]
      exact sum_eq_zero (fun k _ ↦ (piece k).word.2)
    · rw [mulVec_sum]
      exact zero
    intro eq
    apply (piece j).ne
    funext i
    have le : x j i ≤ ∑ k ∈ S.val, x k i :=
      single_le_sum (f := fun k ↦ x k i) (fun k _ ↦ nn i k) hj
    rw [← Finset.sum_apply, eq] at le
    exact le_antisymm le (nn i j)
  have dis : (A : Set (Finset J)).PairwiseDisjoint id :=
    fun S hs T ht ne ↦ apart S hs T ht ne
  have combined (i) : ∑ S, y S i ≤ 1 := by
    calc
      _ = ∑ S ∈ A, ∑ j ∈ S, x j i := by
        simp only [y, Finset.sum_apply]
        exact sum_attach A (fun S ↦ ∑ j ∈ S, x j i)
      _ = ∑ j ∈ A.biUnion id, x j i := (sum_biUnion dis).symm
      _ ≤ 1 := load _ i
  simpa using lim y joint combined

/-- Nonempty blocks whose all-ones word already has zero export. -/
theorem zero_blocks {I : Type} [Fintype I] {N h r c : ℕ}
    {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
    (D : Wings I M P) (one : M *ᵥ (1 : Fin N → ℤ) = 0) (lim : JointLimit M P c) :
    (univ.filter fun b ↦ portion D.owner b 1 ≠ 0 ∧ P *ᵥ portion D.owner b 1 = 0).card ≤ c := by
  let Z := univ.filter fun b ↦ portion D.owner b 1 ≠ 0 ∧ P *ᵥ portion D.owner b 1 = 0
  have word : Word M 1 := ⟨fun _ ↦ Or.inr rfl, one⟩
  let y (b : Z) := portion D.owner b.val 1
  have joint (b : Z) : Word M (y b) ∧ P *ᵥ y b = 0 ∧ y b ≠ 0 :=
    ⟨word.portion D b.val, (mem_filter.mp b.property).2.symm⟩
  have load (i) : ∑ b, y b i ≤ 1 := by
    calc
      _ = ∑ b ∈ Z, portion D.owner b 1 i := sum_attach Z (fun b ↦ portion D.owner b 1 i)
      _ ≤ 1 := by simp [portion]; split <;> decide
  simpa only [Fintype.card_coe] using lim y joint load

end GroupOptimization.GeneralDeltaIP.Flow
