import GeneralDeltaChallenges.Batching
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! # Lots of a fixed factorial weight

Once the total reaches K times K!, some weight class has enough terms to
form one lot of weight K!. Repeating this leaves room for the desired half.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

variable {ι : Type} {K : ℕ} (s : Finset ι) (w : ι → ℕ)

theorem one_lot (hK : 0 < K) (hw : ∀ i ∈ s, 1 ≤ w i ∧ w i ≤ K)
    (hbig : K * K.factorial ≤ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, ∑ i ∈ t, w i = K.factorial := by
  have hmem : ∀ i ∈ s, w i ∈ Icc 1 K := fun i hi ↦ mem_Icc.mpr (hw i hi)
  have hsum : (∑ _j ∈ Icc 1 K, K.factorial) ≤
      ∑ j ∈ Icc 1 K, ∑ i ∈ s with w i = j, w i := by
    rw [sum_fiberwise_of_maps_to hmem w, sum_const, Nat.card_Icc, Nat.add_sub_cancel]
    exact hbig
  obtain ⟨j, hj, hjbig⟩ := exists_le_of_sum_le ⟨1, mem_Icc.mpr ⟨le_rfl, hK⟩⟩ hsum
  obtain ⟨hjpos, hjle⟩ := mem_Icc.mp hj
  obtain ⟨r, hr⟩ := Nat.dvd_factorial hjpos hjle
  have heq (t : Finset ι) (ht : t ⊆ s.filter (fun i ↦ w i = j)) :
      ∑ i ∈ t, w i = j * t.card := by
    rw [sum_congr rfl (g := fun _ ↦ j) (fun i hi ↦ (mem_filter.mp (ht hi)).2),
      sum_const, Nat.mul_comm]
    rfl
  rw [heq _ subset_rfl, hr] at hjbig
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left hjbig hjpos)
  exact ⟨t, ht.trans (filter_subset ..), by rw [heq t ht, hc, hr]⟩

theorem lots (hK : 0 < K) (hw : ∀ i ∈ s, 1 ≤ w i ∧ w i ≤ K)
    (r : ℕ) (hbig : K * K.factorial + r * K.factorial ≤ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, ∑ i ∈ t, w i = r * K.factorial := by
  classical
  induction r generalizing s with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at hbig ⊢
    obtain ⟨t, ht, he⟩ := one_lot s w hK hw (by omega)
    have hdiff := sum_sdiff (f := w) ht
    obtain ⟨u, hu, hue⟩ := ih (s \ t) (fun i hi ↦ hw i (sdiff_subset hi)) (by omega)
    refine ⟨u ∪ t, union_subset (hu.trans sdiff_subset) ht, ?_⟩
    rw [sum_union (disjoint_sdiff.symm.mono_left hu), hue, he]

theorem half_lots (hK : 0 < K) (hw : ∀ i ∈ s, 1 ≤ w i ∧ w i ≤ K)
    {m : ℕ} (hm : K * K.factorial ∣ m) (hmpos : 0 < m)
    (hd : 2 * m ∣ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, 2 * ∑ i ∈ t, w i = ∑ i ∈ s, w i := by
  obtain ⟨q, hq⟩ := hd
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · exact ⟨∅, empty_subset _, by simp [hq]⟩
  have hle := (Nat.le_of_dvd hmpos hm).trans (Nat.le_mul_of_pos_right m hpos)
  have hdiv : K.factorial ∣ m * q :=
    (Nat.dvd_mul_left _ K).trans (hm.trans (Nat.dvd_mul_right _ _))
  obtain ⟨r, hr⟩ := hdiv
  rw [Nat.mul_assoc, hr, Nat.mul_comm K.factorial r] at hq
  rw [hr, Nat.mul_comm K.factorial r] at hle
  obtain ⟨t, ht, he⟩ := lots s w hK hw r (by omega)
  exact ⟨t, ht, by rw [he, hq]⟩

end GroupOptimization.GeneralDeltaIP.Gain
