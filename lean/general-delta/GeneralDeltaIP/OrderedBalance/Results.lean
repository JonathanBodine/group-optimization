import GeneralDeltaIP.OrderedBalance.Atoms

/-! # Balancing ordered darts after bounded feedback deletion

Each deleted vertex contributes at most four times its degree.
The residual signed sum is bounded by the mass of the total vector.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix

theorem Signs.dot_le_mass {V : Type} [Fintype V] {η : V → ℤ} (signs : Signs η)
    (z : V → ℤ) : |η ⬝ᵥ z| ≤ mass z := by
  unfold dotProduct mass
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum (fun v _ ↦ by rw [abs_mul, signs v, one_mul])

theorem orderedBalance : OrderedBalance := by
  intro I V _ _ f d degree X ord
  obtain ⟨η, signs, charge⟩ := ord.charge
  refine ⟨η, signs, ?_⟩
  have cost : (∑ i, 4 * ∑ v ∈ X, |Values f i v|) ≤ 4 * (d : ℤ) * X.card := by
    rw [← mul_sum, sum_comm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by decide)
    have le := sum_le_sum (s := X) (fun v _ ↦ degree v)
    simpa [nsmul_eq_mul, mul_comm] using le
  have total := (sum_le_sum (s := univ) (fun i _ ↦ charge i)).trans cost
  rw [sum_add_distrib, ← dotProduct_sum] at total
  have lo := (abs_le.mp (signs.dot_le_mass (∑ i, Values f i))).1
  linarith

theorem feedbackReduction : FeedbackReduction := by
  intro feedback p d c b hd
  obtain ⟨k, bound⟩ := feedback p d c hd
  refine ⟨b + 4 * d * k, ?_⟩
  intro I V _ _ f pack degree limited small
  obtain ⟨X, size, ord⟩ := bound f pack degree limited
  obtain ⟨η, signs, le⟩ := orderedBalance f d degree X ord
  refine ⟨η, signs, le.trans ?_⟩
  push_cast
  exact add_le_add small (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr size) (by positivity))

end GroupOptimization.GeneralDeltaIP.Flow
