import GeneralDeltaChallenges.Bits

/-!
# Pinned blocks and their sums

These lemmas use no equation or group hypothesis. In particular each
integer coordinate in its window has a canonical binary expansion in the
sense of replication, with the ones placed first.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Lattice.Bits

open Finset Matrix

variable {m : ℕ} {w : Fin m → ℕ}

theorem label_surjective (w : Fin m → ℕ) : Function.Surjective (label w) := by
  intro i
  let t : Fin (max 1 (w i)) := ⟨0, le_max_left 1 (w i)⟩
  exact ⟨(enumerate w).symm ⟨i, t⟩, by simp [label]⟩

theorem total_le {W : ℕ} (h : ∀ i, w i ≤ W) : total w ≤ m * max 1 W := by
  calc
    total w ≤ ∑ _ : Fin m, max 1 W := sum_le_sum fun i _ ↦ max_le_max_left _ (h i)
    _ = m * max 1 W := by simp

theorem allowed_iff {y : Fin (total w) → ℤ} :
    Allowed (w := w) (y ∘ (enumerate w).symm) ↔
      ∀ j, 0 ≤ y j ∧ y j ≤ upper w (label w j) := by
  rw [Allowed, ← (enumerate w).forall_congr_right]
  simp [label]

theorem count_bounds {ξ : Index w → ℤ} (h : Allowed (w := w) ξ) (i : Fin m) :
    0 ≤ count (w := w) ξ i ∧ count (w := w) ξ i ≤ (w i : ℤ) := by
  refine ⟨sum_nonneg fun t _ ↦ (h ⟨i, t⟩).1, ?_⟩
  calc
    count (w := w) ξ i ≤ ∑ _ : Fin (max 1 (w i)), upper w i :=
      sum_le_sum fun t _ ↦ (h ⟨i, t⟩).2
    _ = (w i : ℤ) := by
      by_cases hi : w i = 0
      · simp [upper, hi]
      · simp [upper, hi, show 1 ≤ w i from Nat.pos_of_ne_zero hi]

theorem expand_bounds {x : Fin m → ℤ} (h : ∀ i, x i ≤ (w i : ℤ)) (j : Fin (total w)) :
    0 ≤ expand w x j ∧ expand w x j ≤ upper w (label w j) := by
  have := h (label w j)
  unfold expand upper
  split_ifs <;> omega

private theorem sum_prefix {n : ℕ} {a : ℤ} (ha : 0 ≤ a) (han : a ≤ n) :
    (∑ j : Fin n, if (j.val : ℤ) < a then (1 : ℤ) else 0) = a := by
  have h : (range n).filter (fun j : ℕ ↦ (j : ℤ) < a) = range a.toNat := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if (j : ℤ) < a then (1 : ℤ) else 0),
    sum_boole, h, card_range, Int.toNat_of_nonneg ha]

theorem collect_expand {x : Fin m → ℤ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ (w i : ℤ)) :
    collect w (expand w x) = x := by
  funext i
  have he (j : Index w) : ((enumerate w) ((enumerate w).symm j)).2.val = j.2.val :=
    congrArg (fun p : Index w ↦ p.2.val) ((enumerate w).apply_symm_apply j)
  simp only [collect, count, Function.comp_apply, expand, label, he, Equiv.apply_symm_apply]
  exact sum_prefix (h i).1 ((h i).2.trans (Int.ofNat_le.mpr (le_max_right _ _)))

/-- Summing repetitions commutes with evaluation in every additive group. -/
theorem evaluate {G : Type} [AddCommGroup G] (w : Fin m → ℕ) (g : Fin m → G)
    (y : Fin (total w) → ℤ) : IP.evaluate (g ∘ label w) y = IP.evaluate g (collect w y) := by
  rw [IP.evaluate, IP.evaluate, ← (enumerate w).symm.sum_comp, Fintype.sum_sigma]
  simp only [collect, count, Function.comp_apply, label, Equiv.apply_symm_apply, sum_smul]

theorem mulVec {k : ℕ} (w : Fin m → ℕ) (H : Matrix (Fin k) (Fin m) ℤ)
    (y : Fin (total w) → ℤ) :
    (H.submatrix id (label w)) *ᵥ y = H *ᵥ collect w y := by
  ext i
  simpa [IP.evaluate, Matrix.mulVec, dotProduct, mul_comm] using evaluate w (H i) y

end GroupOptimization.GeneralDeltaIP.Lattice.Bits
