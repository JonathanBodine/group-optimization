import GeneralDeltaIP.PortTree.Offers
import GeneralDeltaIP.PositiveCircuit.Results
import GeneralDeltaIP.ThinLift.Transfer

/-! # The exceptional sides form a packing of private positive words -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

variable {n h K : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem bad_word (tree : SignedModel T S) (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) {r} (bad : H.Bad r) :
    ∃ x, PositiveWord T H.F x ∧ ∀ a, x a ≠ 0 → H.owner a = r := by
  obtain ⟨w, hw, zero, ne⟩ := bad
  have ker := detached tree hw.1 zero
  have hk : realMatrix T *ᵥ realGain (w ∘ Sum.inl) = 0 := by
    rw [real_image, ker]
    ext
    simp [realGain]
  have pos (a) : 0 ≤ realGain (w ∘ Sum.inl) a := by
    change (0 : ℝ) ≤ (w (.inl a) : ℝ)
    exact_mod_cast (hw.2 a : (0:ℤ) ≤ w (.inl a))
  have nz : realGain (w ∘ Sum.inl) ≠ 0 := by
    intro hh
    apply ne
    ext a
    simpa [realGain] using congrFun hh a
  obtain ⟨x, bits, kx, nx, sub⟩ := positive_subword tu full _ pos nz hk
  have use (a) (ha : x a ≠ 0) := hw.1.support a (fun e ↦ ha (sub a (by simp [realGain, e])))
  exact ⟨x, ⟨fun a h ↦ by by_contra e; exact h (use a e).1, bits, kx, nx⟩,
    fun a h ↦ (use a h).2⟩

theorem bad_count (tree : SignedModel T S) (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) (lim : PackLimit T H.F K) :
    H.exceptional.card ≤ K := by
  let e := H.exceptional.equivFin.symm
  have mem (i) : H.Bad (e i) := (mem_filter.mp (e i).property).2
  choose f hf owner using fun i ↦ H.bad_word tree tu full (mem i)
  apply lim _ f hf
  intro a
  by_cases h : ∃ i, f i a ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _) (fun l _ ne ↦ ?_)]
    · exact ((hf i).2.1 a).elim (fun eq ↦ eq.trans_le zero_le_one) Eq.le
    by_contra nz
    exact ne (e.injective (Subtype.ext ((owner l a nz).symm.trans (owner i a hi))))
  · push Not at h
    simp [h]

theorem discard_count (ρ : Coordinates N k ≃ Fin n) (tree : SignedModel T S)
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (lim : PackLimit T H.F K) : (H.discard ρ).card ≤ 3 * K := by
  calc
    _ ≤ ∑ _r ∈ H.exceptional, 3 := card_biUnion_le.trans (sum_le_sum
      fun _r _ ↦ card_image_le.trans (by simp))
    _ = 3 * H.exceptional.card := by simp [mul_comm]
    _ ≤ 3 * K := Nat.mul_le_mul_left _ (H.bad_count tree tu full lim)

end GroupOptimization.GeneralDeltaIP.Packing.Hub
