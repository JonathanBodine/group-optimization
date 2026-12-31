import GeneralDeltaChallenges.CubicBonus

/-! # Hamming penalties preserve supermodularity under maximization -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic

open Finset
open scoped Classical

variable {D : Bits → Prop} {w : Bits → ℤ} {H : ℤ}

private theorem distance_order (a b u v : Bits) :
    hamming (a ⊓ b) (u ⊓ v) + hamming (a ⊔ b) (u ⊔ v) ≤ hamming a u + hamming b v := by
  unfold hamming
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have bit : ∀ x y p q : Bool,
      (if x ⊓ y = p ⊓ q then (0 : ℤ) else 1) + (if x ⊔ y = p ⊔ q then 0 else 1) ≤
      (if x = p then 0 else 1) + (if y = q then 0 else 1) := by decide
  exact bit (a i) (b i) (u i) (v i)

private theorem distance_pos {a b : Bits} (ne : a ≠ b) : 1 ≤ hamming a b := by
  obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
  have le := single_le_sum (f := fun j ↦ if a j = b j then (0 : ℤ) else 1)
    (fun _ _ ↦ by split <;> omega) (mem_univ i)
  simpa [hamming, diff] using le

theorem attain (ne : ∃ b, D b) (w : Bits → ℤ) (H : ℤ) (t : Bits) :
    ∃ b, D b ∧ extend D w H t = w b - H * hamming t b := by
  have live : (univ.filter D).Nonempty := by simpa [Finset.Nonempty] using ne
  rw [extend, dite_eq_left live]
  obtain ⟨b, hb, eq⟩ := exists_mem_eq_sup' live (fun b ↦ w b - H * hamming t b)
  exact ⟨b, (mem_filter.mp hb).2, eq⟩

theorem candidate (t : Bits) {b : Bits} (hb : D b) :
    w b - H * hamming t b ≤ extend D w H t := by
  have mem : b ∈ univ.filter D := mem_filter.mpr ⟨mem_univ _, hb⟩
  rw [extend, dite_eq_left (show (univ.filter D).Nonempty from ⟨b, mem⟩)]
  exact le_sup' (fun u ↦ w u - H * hamming t u) mem

theorem extend_super (ne : ∃ b, D b) (nn : 0 ≤ H)
    (sm : ∀ a b, D a → D b → D (a ⊓ b) ∧ D (a ⊔ b) ∧ w a + w b ≤ w (a ⊓ b) + w (a ⊔ b))
    (a b : Bits) : extend D w H a + extend D w H b ≤
      extend D w H (a ⊓ b) + extend D w H (a ⊔ b) := by
  obtain ⟨u, hu, eu⟩ := attain ne w H a
  obtain ⟨v, hv, ev⟩ := attain ne w H b
  obtain ⟨lo, hi, sum⟩ := sm u v hu hv
  apply le_trans _ (add_le_add (candidate _ lo) (candidate _ hi))
  rw [eu, ev]
  have le := mul_le_mul_of_nonneg_left (distance_order a b u v) nn
  linarith only [sum, le]

theorem extend_bound (ne : ∃ b, D b) (nn : 0 ≤ H) (B : ℤ) (bound : ∀ t, D t → |w t| ≤ B) :
    (2 * B ≤ H → ∀ t, D t → extend D w H t = w t) ∧
    (∀ t, ¬ D t → extend D w H t ≤ B - H) := by
  have strict (t b) (hb : D b) (diff : t ≠ b) : w b - H * hamming t b ≤ B - H := by
    have le := mul_le_mul_of_nonneg_left (distance_pos diff) nn
    rw [mul_one] at le
    exact sub_le_sub (abs_le.mp (bound _ hb)).2 le
  constructor
  · intro large t ht
    obtain ⟨b, hb, eq⟩ := attain ne w H t
    by_cases same : t = b
    · simpa [same, hamming] using eq
    refine le_antisymm (eq.trans_le ((strict _ _ hb same).trans ?_)) ?_
    · have low := (abs_le.mp (bound t ht)).1
      omega
    · simpa [hamming] using (candidate (w := w) (H := H) t ht)
  · intro t missing
    obtain ⟨b, hb, eq⟩ := attain ne w H t
    exact eq.trans_le (strict t b hb (fun same ↦ missing (same.symm ▸ hb)))

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic
