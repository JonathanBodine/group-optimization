import GeneralDeltaIP.Halving.Results
import GeneralDeltaIP.Batching.Results
import GeneralDeltaChallenges.Paper7Interpolation

/-! # Labelled conformal parts for Theorem 7.1 and Lemma 7.3 -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Finset Gain
open private primitive_dvd half_gain conformal_sum from GeneralDeltaIP.Halving.Results

variable {N h r a B : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ} {γ : Fin N → G}

/-- Combine the parts of a splitting in disjoint zero-label blocks.
Every subfamily still gives a conformal summand. -/
theorem blocks (ha : Fintype.card G ≤ a) (split : Splits T W B)
    {u : Fin N → ℤ} (hT : T *ᵥ u = 0) (hγ : label γ u = 0) (hw : W *ᵥ u ≠ 0) :
    ∃ (p q : Fin r → ℤ) (k : ℕ) (s : Finset (Finset (Fin k))) (w : Finset (Fin k) → ℕ),
      q ⬝ᵥ p = 1 ∧ W *ᵥ u = ((∑ i ∈ s, w i : ℕ) : ℤ) • p ∧
      (∀ i ∈ s, 1 ≤ w i ∧ w i ≤ a * B) ∧
      ∀ d ⊆ s, ∃ v, T *ᵥ v = 0 ∧ label γ v = 0 ∧ W *ᵥ v = ((∑ i ∈ d, w i : ℕ) : ℤ) • p ∧
        ∀ i, min 0 (u i) ≤ v i ∧ v i ≤ max 0 (u i) := by
  obtain ⟨p, q, k, v, b, hqp, hsum, hv⟩ := split u hT hw
  have hlabels : ∑ i, label γ (v i) = 0 := by rw [← label_sum, hsum, hγ]
  obtain ⟨s, hd, hu, hb⟩ := zero_blocks univ (fun i => label γ (v i)) hlabels
  let w (e : Finset (Fin k)) := ∑ i ∈ e, b i
  have gain (d : Finset (Finset (Fin k))) (hds : d ⊆ s) :
      W *ᵥ (∑ i ∈ d.biUnion id, v i) = ((∑ i ∈ d, w i : ℕ) : ℤ) • p := by
    have he : ∑ i ∈ d, w i = ∑ i ∈ d.biUnion id, b i := by
      rw [sum_biUnion (hd.subset (coe_subset.mpr hds))]
      rfl
    rw [he, mulVec_sum, Nat.cast_sum, sum_smul]
    exact sum_congr rfl fun i _ => (hv i).2.1
  refine ⟨p, q, k, s, w, hqp, ?_, ?_, ?_⟩
  · simpa only [hu, hsum] using gain s (Subset.refl _)
  · intro e he
    obtain ⟨hne, hc, _⟩ := hb e he
    refine ⟨sum_pos (f := b) (fun i _ => (hv i).2.2.1.1) hne, ?_⟩
    calc
      w e ≤ ∑ _i ∈ e, B := sum_le_sum (fun i _ => (hv i).2.2.1.2)
      _ = e.card * B := by rw [sum_const]; rfl
      _ ≤ a * B := Nat.mul_le_mul_right B (hc.trans ha)
  · intro d hds
    refine ⟨_, ?_, ?_, gain d hds, conformal_sum hsum (fun i => (hv i).2.2.2) _⟩
    · rw [mulVec_sum]
      exact sum_eq_zero fun i _ => (hv i).1
    · rw [label_sum, sum_biUnion (hd.subset (coe_subset.mpr hds))]
      exact sum_eq_zero fun e he => (hb e (hds he)).2.2

theorem halves (ha : Fintype.card G ≤ a) (hB : 0 < B) (split : Splits T W B) :
    Halves T W γ (a * B * (a * B).factorial) := by
  intro u z hT hγ hW
  by_cases hz : W *ᵥ u = 0
  · refine ⟨0, mulVec_zero T, label_zero γ, ?_, fun j => ⟨min_le_left _ _, le_max_left _ _⟩⟩
    rw [mulVec_zero]
    apply half_gain
    rw [smul_zero, ← hW, hz]
  obtain ⟨p, q, k, s, w, hp, ht, hw, hs⟩ := blocks ha split hT hγ hz
  have hK := Nat.mul_pos (Fintype.card_pos.trans_le ha) hB
  obtain ⟨d, hd, he⟩ := half_lots s w hK hw dvd_rfl (Nat.mul_pos hK (Nat.factorial_pos _))
    (primitive_dvd hp (ht.symm.trans hW))
  obtain ⟨v, ht', hg, hw', hbox⟩ := hs d hd
  refine ⟨v, ht', hg, ?_, hbox⟩
  rw [hw']
  apply half_gain
  rw [← mul_smul, ← hW, ht, ← he, Nat.cast_mul, Nat.cast_ofNat]

/-- A positive multiple in the gain image suffices to realize the prescribed
multiple. This does not assume that the gain image has full rank. -/
theorem transfer (ha : Fintype.card G ≤ a) (split : Splits T W B)
    {u : Fin N → ℤ} {z : Fin r → ℤ} {n : ℤ}
    (hn : n ≠ 0) (hT : T *ᵥ u = 0) (hγ : label γ u = 0) (hW : W *ᵥ u = n • z) :
    ∃ v, T *ᵥ v = 0 ∧ label γ v = 0 ∧ W *ᵥ v = ((a * B * (a * B).factorial : ℕ) : ℤ) • z := by
  by_cases hz : W *ᵥ u = 0
  · have he : z = 0 := (smul_eq_zero.mp (hW.symm.trans hz)).resolve_left hn
    exact ⟨0, mulVec_zero T, label_zero γ, by rw [he, mulVec_zero, smul_zero]⟩
  obtain ⟨p, q, k, s, w, hp, ht, hw, hs⟩ := blocks ha split hT hγ hz
  have hnz : s.Nonempty := by
    by_contra h
    apply hz
    simpa [not_nonempty_iff_eq_empty.mp h] using ht
  obtain ⟨i, hi⟩ := hnz
  obtain ⟨v, ht', hg, hw', _⟩ := hs {i} (singleton_subset_iff.mpr hi)
  rw [sum_singleton] at hw'
  obtain ⟨j, hj⟩ := (Nat.dvd_factorial (hw i hi).1 (hw i hi).2).trans
    (Nat.dvd_mul_left (a * B).factorial (a * B))
  have hz' : z = (q ⬝ᵥ z) • p := by
    have e := congrArg (fun x => q ⬝ᵥ x) (hW.symm.trans ht)
    simp only [dotProduct_smul, hp, smul_eq_mul, mul_one] at e
    apply smul_right_injective _ hn
    change n • z = n • (q ⬝ᵥ z) • p
    rw [← mul_smul, e, ← hW, ht]
  refine ⟨(q ⬝ᵥ z) • (j : ℤ) • v, ?_, ?_, ?_⟩
  · rw [mulVec_smul, mulVec_smul, ht', smul_zero, smul_zero]
  · rw [label_smul, label_smul, hg, smul_zero, smul_zero]
  · rw [mulVec_smul, mulVec_smul, hw', ← mul_smul (j : ℤ), mul_comm (j : ℤ),
      ← Nat.cast_mul, ← hj, smul_comm, ← hz']

end GroupOptimization.GeneralDeltaIP.Paper.S7
