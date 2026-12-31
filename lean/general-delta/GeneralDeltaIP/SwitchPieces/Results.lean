import GeneralDeltaIP.SwitchPieces.Restriction
import GeneralDeltaIP.PieceBound.Results

/-! # Switching the mass-two pieces

The mass deficit bounds the total mass of all discarded pieces.
This bounds both the imbalance of the remaining darts and the cost
of restoring the discarded pieces after choosing the signs.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix

theorem abs_dot_le {V : Type} [Fintype V] {η : V → ℤ} (h : Signs η) (x : V → ℤ) :
    |η ⬝ᵥ x| ≤ mass x := by
  unfold dotProduct mass
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [abs_mul, h i, one_mul]

private theorem imbalance {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {w : I → V → ℤ} (total : ∑ i, w i = 0) (A : Finset I) :
    mass (∑ i ∈ A, w i) ≤ ∑ i ∈ Aᶜ, mass (w i) := by
  have eq := eq_neg_of_add_eq_zero_left ((sum_add_sum_compl A w).trans total)
  rw [eq]
  unfold mass
  simp only [Pi.neg_apply, abs_neg, Finset.sum_apply]
  rw [sum_comm (s := Aᶜ)]
  exact sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _

theorem switchReduction : SwitchReduction := by
  classical
  intro deletion s c
  obtain ⟨K, balance⟩ := deletion s (6*c+1) c (2*c) (by omega)
  refine ⟨K + 2*c, ?_⟩
  intro V I _ _ L pack w ok total lim
  have small (i) := (ok i).1
  obtain ⟨deficit, degree⟩ := pieceBound w c small total lim
  let A := univ.filter (fun i ↦ mass (w i) = 2)
  have cost : ∑ i ∈ Aᶜ, mass (w i) ≤ 2 * (c : ℤ) := by
    refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset_of_nonneg
      (subset_univ Aᶜ) (fun i _ _ ↦ sub_nonneg.mpr (small i))).trans deficit)
    intro i hi
    have ne : mass (w i) ≠ 2 := by simpa [A] using hi
    have := small i
    omega
  choose f mem eq using fun i : A ↦ (ok i).2 (mem_filter.mp i.property).2
  have sub : Set.range f ⊆ L := by rintro _ ⟨i, rfl⟩; exact mem i
  have values : Values f = w ∘ Subtype.val := funext eq
  have deg : Degree f (6*c+1) := by
    intro v
    rw [values]
    change ∑ i : A, |w i.val v| ≤ _
    rw [sum_coe_sort A (fun i ↦ |w i v|)]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ ↦ abs_nonneg _)).trans ?_
    exact (degree v).trans (by omega)
  have limited : Limited (Values f) c := by
    rw [values]
    exact lim.reindex ⟨Subtype.val, Subtype.val_injective⟩
  have residual : mass (∑ i, Values f i) ≤ ((2*c : ℕ) : ℤ) := by
    rw [values]
    change mass (∑ i : A, w i.val) ≤ _
    rw [sum_coe_sort A w]
    exact (imbalance total A).trans (by simpa using cost)
  obtain ⟨η, signs, bound⟩ := balance f (lift_pack_mono sub pack) deg limited residual
  refine ⟨η, signs, ?_⟩
  rw [values] at bound
  change ∑ i : A, |η ⬝ᵥ w i.val| ≤ (K : ℤ) at bound
  rw [sum_coe_sort A (fun i ↦ |η ⬝ᵥ w i|)] at bound
  rw [← sum_add_sum_compl A, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact add_le_add bound ((sum_le_sum fun i _ ↦ abs_dot_le signs (w i)).trans cost)

end GroupOptimization.GeneralDeltaIP.Flow
