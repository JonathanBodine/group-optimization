import GeneralDeltaChallenges.Frame
import GeneralDeltaIP.WordExchange.Types
import GeneralDeltaIP.WordToggle.Results
import GeneralDeltaIP.WordApprox.Results
import GeneralDeltaIP.WordQuota.Results
import GeneralDeltaIP.WordTotals.Results

/-!
# Binary cuts from rounding on a class of equation spaces

Two-part rounding bounds the number of distinct readings in a
minimum-energy maximum partition. Rounding once more at that bound
corrects the selected multiplicities. Both arguments work with the
given equations and require no total unimodularity.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N n h r a d B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {P : Family}

open Finset

theorem ClassRounding.types (round : ClassRounding P a d) :
    ∃ K : ℕ, ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → Frame T W d → Fits P T →
      ∀ z, (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 → z ≠ 0 →
        ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Maximum T z f ∧
          (univ.image (readings W f)).card ≤ K := by
  obtain ⟨ε, L, he, hl, pair⟩ := round 2
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  let Q := q + 3
  have large : 2 < Q := by unfold Q; omega
  have pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have small : 1 / (Q : ℝ) ≤ ε := by
    rw [div_le_iff₀ pos, mul_comm]
    apply (div_le_iff₀ he).mp
    exact hq.le.trans (by exact_mod_cast (show q ≤ Q by unfold Q; omega))
  let M := L * Q * (Q + 1)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M ^ a, ?_⟩
  intro N h r T W hr frame fit z hz ker nz
  obtain ⟨m, f, hf, low⟩ := optimal_parts T W z hz ker nz
  refine ⟨m, f, hf, (mod_count hm _ ?_).trans (Nat.pow_le_pow_right hm hr)⟩
  exact Exchange.distinct hz hf.toPartition low (pair T W hr frame fit z hz ker f hf)
    hl large small

/-- The threshold for a single partition uses just its type count,
the correction modulus and the rounding radius. -/
theorem Partition.cut_threshold (K L : ℕ) (hl : 0 < L) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ {N h r m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
      {W : Matrix (Fin r) (Fin N) ℤ} {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ},
      Partition T z f → (univ.image (readings W f)).card ≤ K → OnParts T W f K L ε →
      ∀ p : Fin r → ℤ, ∀ n : ℕ, W *ᵥ z = (n : ℤ) • p → B < n →
        ∃ (v : Fin N → ℤ) (j : ℕ), 0 < j ∧ j < n ∧ T *ᵥ v = 0 ∧
          W *ᵥ v = (j : ℤ) • p ∧ ∀ i, 0 ≤ v i ∧ v i ≤ z i := by
  obtain ⟨B, hb, approx⟩ := approximate_counts K L hl ε he
  refine ⟨B, hb, ?_⟩
  intro N h r m T W z f part count round p n gain large
  have pos : 0 < n := hb.trans large
  let S := univ.image (readings W f)
  let g : Fin m → S := fun i ↦ ⟨_, mem_image_of_mem (readings W f) (mem_univ i)⟩
  have size : Fintype.card S ≤ K := by rw [Fintype.card_coe]; exact count
  let mult := fun y ↦ (univ.filter (fun i ↦ g i = y)).card
  obtain ⟨j, b, hj, lt, dvd, close⟩ := approx size mult n large
  have proper : (j : ℝ) / n < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast lt
  obtain ⟨A, s, x, signs, bound, box, selected, errors⟩ :=
    quota g b ((j : ℝ) / n) ε (by positivity) proper he
      (fun y ↦ (close y).1) (fun y ↦ (close y).2.2)
  have total : ∑ i, readings W f i = (n : ℤ) • p := by
    rw [← gain, ← part.total, mulVec_sum]
    rfl
  obtain ⟨w, eq, read⟩ := quota_reading g Subtype.val b A s x p pos dvd
    (fun y ↦ (close y).2.1) total selected errors
  obtain ⟨v, ker, value, sub⟩ := part.toggle round A s x w signs (bound.trans size) box read
  exact ⟨v, j, hj, lt, ker, value.trans eq, sub⟩

theorem ClassRounding.words (round : ClassRounding P a d) :
    ∃ B, 0 < B ∧ ClassWords P a d B := by
  obtain ⟨K, types⟩ := round.types
  obtain ⟨ε, L, he, hl, small⟩ := round K
  obtain ⟨B, hb, cut⟩ := Partition.cut_threshold K L hl ε he
  refine ⟨B, hb, ?_⟩
  intro N h r T W hr frame fit z p q n hz ker prim gain large
  have nz : z ≠ 0 := by
    intro eq
    have test := congrArg (fun y ↦ q ⬝ᵥ y) gain
    simp only [eq, mulVec_zero, dotProduct_zero, dotProduct_smul, prim, smul_eq_mul,
      mul_one] at test
    omega
  obtain ⟨m, f, hf, count⟩ := types T W hr frame fit z hz ker nz
  exact cut hf.toPartition count (small T W hr frame fit z hz ker f hf) p n gain large

end GroupOptimization.GeneralDeltaIP.Gain
