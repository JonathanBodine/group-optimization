import GroupOptimization.DeltaModularIP.Shared.Piercing.Two
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

/-- Retain one witness per intersecting pair. The restriction of each interval
is a closed interval in the resulting finite order. -/
private theorem restrictIntervals {I O : Type} [Fintype I] [LinearOrder O]
    (A : I → Set O) (hA : ∀ i, (A i).Nonempty ∧ (A i).OrdConnected) :
    ∃ (S : Finset O) (a b : I → ↥S), (∀ i, a i ≤ b i) ∧
      (∀ i x, x ∈ Set.Icc (a i) (b i) → x.val ∈ A i) ∧
      ∀ i j, (A i ∩ A j).Nonempty →
        ∃ x, x ∈ Set.Icc (a i) (b i) ∧ x ∈ Set.Icc (a j) (b j) := by
  classical
  have pick (ij : I × I) : ∃ x ∈ A ij.1, (A ij.1 ∩ A ij.2).Nonempty → x ∈ A ij.2 := by
    by_cases h : (A ij.1 ∩ A ij.2).Nonempty
    · obtain ⟨x, hx, hy⟩ := h
      exact ⟨x, hx, fun _ ↦ hy⟩
    · obtain ⟨x, hx⟩ := (hA ij.1).1
      exact ⟨x, hx, fun h' ↦ (h h').elim⟩
  choose f hf hg using pick
  let S := Finset.univ.image f
  let w (ij : I × I) : ↥S := ⟨f ij, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let D (i : I) := Finset.univ.filter fun x : ↥S ↦ x.val ∈ A i
  have mem (i) (x : ↥S) : x ∈ D i ↔ x.val ∈ A i := by simp [D]
  have ne (i) : (D i).Nonempty := ⟨w (i, i), (mem _ _).2 (hf (i, i))⟩
  let a i := (D i).min' (ne i)
  let b i := (D i).max' (ne i)
  have inside (i) (x : ↥S) (hx : x.val ∈ A i) : x ∈ Set.Icc (a i) (b i) :=
    ⟨Finset.min'_le _ _ ((mem i x).2 hx), Finset.le_max' _ _ ((mem i x).2 hx)⟩
  refine ⟨S, a, b, fun i ↦ Finset.min'_le _ _ (Finset.max'_mem _ _), ?_, ?_⟩
  · intro i x hx
    exact (hA i).2.out ((mem i (a i)).1 (Finset.min'_mem _ _))
      ((mem i (b i)).1 (Finset.max'_mem _ _)) hx
  · intro i j h
    exact ⟨w (i, j), inside i _ (hf (i, j)), inside j _ (hg (i, j) h)⟩

/-- Lemma 13.5 (Two-interval families). In two disjoint linear orders, a finite
family of unions of two nonempty intervals with packing number at most b
has a transversal of at most 8b points in total. The orders may be infinite. -/
theorem twoIntervalFamilies {I O₁ O₂ : Type} [Fintype I] [LinearOrder O₁] [LinearOrder O₂]
    (b : ℕ) (_hb : 1 ≤ b) (A : I → Set O₁) (B : I → Set O₂)
    (hA : ∀ i, (A i).Nonempty ∧ (A i).OrdConnected)
    (hB : ∀ i, (B i).Nonempty ∧ (B i).OrdConnected)
    (hpack : ∀ D : Finset I, (D : Set I).Pairwise
      (fun i j ↦ Disjoint (twoIntervals A B i) (twoIntervals A B j)) → D.card ≤ b) :
    ∃ (X : Finset O₁) (Y : Finset O₂), X.card + Y.card ≤ 8 * b ∧
      ∀ i, (↑X ∩ A i : Set O₁).Nonempty ∨ (↑Y ∩ B i : Set O₂).Nonempty := by
  classical
  obtain ⟨S, a, a', ha, ma, ia⟩ := restrictIntervals A hA
  obtain ⟨T, c, c', hc, mc, ic⟩ := restrictIntervals B hB
  have budget : Shared.Piercing.budget
      (Shared.Piercing.pair a a' c c') Finset.univ b := by
    intro D _ hD
    apply hpack D
    intro i hi j hj hij
    have hd := Set.disjoint_left.mp (hD hi hj hij)
    apply Set.disjoint_left.mpr
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hy
    · have hx' : x ∈ A j := by simpa [twoIntervals] using hy
      obtain ⟨z, zi, zj⟩ := ia i j ⟨x, hx, hx'⟩
      exact hd (Or.inl ⟨z, zi, rfl⟩) (Or.inl ⟨z, zj, rfl⟩)
    · have hx' : x ∈ B j := by simpa [twoIntervals] using hy
      obtain ⟨z, zi, zj⟩ := ic i j ⟨x, hx, hx'⟩
      exact hd (Or.inr ⟨z, zi, rfl⟩) (Or.inr ⟨z, zj, rfl⟩)
  obtain ⟨X, Y, size, hit⟩ := Shared.Piercing.twoOrders a a' c c' b ha hc budget
  refine ⟨X.toFinset.image Subtype.val, Y.toFinset.image Subtype.val, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card'] at size
    exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans size
  · intro i
    rcases hit i with ⟨x, hx, hi⟩ | ⟨x, hx, hi⟩
    · exact Or.inl ⟨x.val, Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hx), ma i x hi⟩
    · exact Or.inr ⟨x.val, Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hx), mc i x hi⟩

end GroupOptimization.DeltaModularIP
end
