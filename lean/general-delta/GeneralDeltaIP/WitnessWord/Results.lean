import GeneralDeltaIP.WitnessWord.Assembly
import GeneralDeltaIP.PieceLimit.Results
import GeneralDeltaIP.SwitchPieces.Results

/-! # Bounding the price of one block

Partition both the word and its complement into circuits. Together
they form a partition of the all-ones word, so the piece degree bound
applies at every site. A private block uses at most three sites.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix

variable {I : Type} {N h r c : ℕ} {M : Matrix (Fin h) (Fin N) ℤ}
  {P : Matrix (Fin r) (Fin N) ℤ}

theorem Wings.export_bound (D : Wings I M P) (one : M *ᵥ (1 : Fin N → ℤ) = 0)
    (total : P *ᵥ (1 : Fin N → ℤ) = 0) (lim : JointLimit M P c)
    {y : Fin N → ℤ} (word : Word M y) (v : Fin r) : |(P *ᵥ y) v| ≤ 6 * (c : ℤ) := by
  obtain ⟨m, f, pf, sf⟩ := piecePartition M D.tu y word
  obtain ⟨n, g, pg, sg⟩ := piecePartition M D.tu _ (word.complement one)
  let z := Sum.elim f g
  have pieces (j) : Piece M (z j) := by
    cases j with
    | inl i => exact pf i
    | inr i => exact pg i
  have all : ∑ j, z j = 1 := by
    simp [Fintype.sum_sum_type, z, sf, sg]
  have exports : ∑ j, P *ᵥ z j = 0 := by rw [← mulVec_sum, all, total]
  have bound := (pieceBound _ c (fun j ↦ D.small _ (pieces j).2) exports
    (pieceLimit M P lim z pieces all)).2 v
  rw [Fintype.sum_sum_type] at bound
  rw [← sf, mulVec_sum, Finset.sum_apply]
  exact (abs_sum_le_sum_abs _ _).trans
    ((le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)).trans bound)

theorem partPrice : PartPrice := by
  intro N h r c I _ M P D one total lim η signs b x word
  have supp : OnSites (D.sites b) (D.value b x) :=
    D.support (word.portion D b) (portion_part _ _ _)
  refine (abs_dot_le signs _).trans ?_
  unfold mass
  rw [← sum_subset (subset_univ (D.sites b)) (fun i _ hi ↦ by rw [supp i hi, abs_zero])]
  calc
    _ ≤ ∑ _i ∈ D.sites b, 6 * (c : ℤ) :=
      sum_le_sum (fun i _ ↦ D.export_bound one total lim (word.portion D b) i)
    _ = ((D.sites b).card : ℤ) * (6 * c) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * (6 * c) := mul_le_mul_of_nonneg_right (by exact_mod_cast D.arity b) (by positivity)
    _ = _ := by ring

end GroupOptimization.GeneralDeltaIP.Flow
