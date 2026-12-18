import GroupOptimization.BorderRank.Corner
import GroupOptimization.Wall.OpenPacking
import GroupOptimization.BorderRank.Walks

/-!
# A single bordered test for the open-packing theorem

Paper II, §7.1. The lower right corner may be any matrix over the arc
field, fixed for the character sum. We obtain the arbitrary-corner
identity from GainGraphs's expansion along constant rows and the old
small-minor equations. For the rank drop only the full border size
is needed. The new argument tests the same determinant on every
character, giving a zero column in each nontrivial case.
-/

noncomputable section

namespace GroupOptimization.Wall.BorderRank

open GainGraphs
open scoped Classical

open private weighted_shift selectSubmatrix
  from GroupOptimization.EP.CharacterCut

variable {G V E : Type*} [AddCommGroup G] [Fintype V] [Fintype E]
    {D : GainMultidigraph V E G} {A B : Finset V} {ρ : G} {k : ℕ}

/-- The row and column lists may have repetitions. -/
def border (D : GainMultidigraph V E G) (χ : AddChar G ℂ)
    (i : Fin k → A) (j : Fin k → B) (C : Matrix (Fin k) (Fin k) (ArcField V E)) :=
  Matrix.fromBlocks (matrix D χ) (unitColumns V E fun p ↦ j p)
    (unitColumns V E fun p ↦ i p).transpose C

variable [Fintype G]

theorem schur (χ : AddChar G ℂ) (i : Fin k → A) (j : Fin k → B)
    (C : Matrix (Fin k) (Fin k) (ArcField V E)) :
    (border D χ i j C).det = (matrix D χ).det * (C - (ports D χ A B).submatrix i j).det := by
  let := Matrix.invertibleOfIsUnitDet (matrix D χ) (isUnit_iff_ne_zero.mpr (invertible D χ))
  rw [border, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, selectSubmatrix]
  rfl

/-- The weighted relation with arbitrary corner, including size zero.
The same matrix C is used for every summand. -/
theorem identity (h : Missing D A B ρ) (hk : k ≤ Fintype.card G - 1)
    (i : Fin k → A) (j : Fin k → B) (C : Matrix (Fin k) (Fin k) (ArcField V E)) :
    (∑ χ : AddChar G ℂ, fieldConst V E (χ (-ρ)) * (border D χ i j C).det) = 0 := by
  have H := weighted_shift (fun χ ↦ ports D χ A B)
    (fun χ ↦ fieldConst V E (χ (-ρ)) * (matrix D χ).det) k
    (fun s hs ↦ minor_relation h s (hs.trans hk)) i j (-C)
  rw [← mul_zero ((-1 : ArcField V E) ^ k), ← H, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [schur, show C - (ports D χ A B).submatrix i j =
    -(-C + (ports D χ A B).submatrix i j) by abel, Matrix.det_neg, Fintype.card_fin]
  ring

/-- It suffices to have the identities for borders of size exactly
the number of nontrivial characters. No smaller-minor hypothesis occurs. -/
theorem rank_of_full_border
    (h : ∀ (i : Fin (Fintype.card G - 1) → A) (j : Fin (Fintype.card G - 1) → B)
      (C : Matrix (Fin (Fintype.card G - 1)) (Fin (Fintype.card G - 1)) (ArcField V E)),
      (∑ χ : AddChar G ℂ, fieldConst V E (χ (-ρ)) * (border D χ i j C).det) = 0) :
    ∃ χ : AddChar G ℂ, χ ≠ 1 ∧
      (ports D 1 A B - ports D χ A B).rank < Fintype.card G - 1 := by
  apply rank_of_corner (fun χ ↦ ports D χ A B)
    (fun χ ↦ fieldConst V E (χ (-ρ)) * (matrix D χ).det)
    (mul_ne_zero (by simp [fieldConst]) (invertible D 1))
  intro i j C
  simpa only [schur, mul_assoc] using h i j C

theorem rank_drop (h : Missing D A B ρ) :
    ∃ χ : AddChar G ℂ, χ ≠ 1 ∧
      (ports D 1 A B - ports D χ A B).rank < Fintype.card G - 1 :=
  rank_of_full_border (identity h le_rfl)

/-- Theorem 7.1 for arbitrary sets of starting and ending vertices.
They need not be disjoint or have any restriction on incident arcs.
Paths use distinct vertices and may meet unused terminals internally. -/
theorem open_packings (h : Missing D A B ρ) :
    ∃ (X : Finset V) (χ : AddChar G ℂ), χ ≠ 1 ∧
      (ports D 1 A B - ports D χ A B).rank < Fintype.card G - 1 ∧
      X.card ≤ 2 * (ports D 1 A B - ports D χ A B).rank ∧
      X.card ≤ 2 * (Fintype.card G - 2) ∧
      ∀ W : Walk D, W.start ∈ A → W.finish ∈ B → W.Avoids X → χ W.gain = 1 := by
  obtain ⟨χ,hn,hr⟩ := rank_drop h
  obtain ⟨ψ,rfl⟩ := (characters G).surjective χ
  obtain ⟨X,size,walk⟩ := walks D ⊥ ψ A B
  rw [rankDifference,← ports_eq,← ports_eq,trivial] at size
  exact ⟨X,_,hn,hr,size,by omega,walk⟩

end GroupOptimization.Wall.BorderRank
