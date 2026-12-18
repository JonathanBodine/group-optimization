import GroupOptimization.Regular.Exchange

/-!
# A rank bound from the number of minor magnitudes

A basis of the error rows and the original coordinate basis together form
a set with independent weight classes. Indeed, on each class the error
is a fixed linear projection which kills the coordinate rows of that class.
This avoids summing the dimensions of the individual blocks.
-/

namespace GroupOptimization.Regular

open Polyhedra Matrix Finset
open scoped Classical

variable {p n : ℕ} {M E : Mat ℚ p n} {u : Vec ℚ p} {r : Fin n → Fin p}

/-- Choose independent row labels achieving the row rank, including at rank zero. -/
theorem independent_rows (E : Mat ℚ p n) :
    ∃ I : Finset (Fin p), LinearIndepOn ℚ E (I : Set (Fin p)) ∧ I.card = E.rank := by
  obtain ⟨S, _, _, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ E) (Set.empty_subset Set.univ)
  have hsp : Submodule.span ℚ (Set.range E) = Submodule.span ℚ (E '' S) :=
    le_antisymm (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hs ⟨i, Set.mem_univ _, rfl⟩))
      (Submodule.span_mono (Set.image_subset_range _ _))
  refine ⟨S.toFinset, by simpa, ?_⟩
  rw [Matrix.rank_eq_finrank_span_row]
  change _ = Module.finrank ℚ (Submodule.span ℚ (Set.range E))
  rw [hsp, finrank_span_set_eq_ncard hi.id_image, hi.injOn.ncard_image]
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext
  simp

private theorem independent_union {I B : Finset (Fin p)}
    (hi : LinearIndepOn ℚ E (I : Set (Fin p)))
    (hb : LinearIndepOn ℚ M (B : Set (Fin p))) (hz : ∀ i ∈ B, E i = 0)
    (hπ : ∀ a : ℚ, ∃ π : Vec ℚ n →ₗ[ℚ] Vec ℚ n, ∀ i, u i = a → π (M i) = E i) :
    IndependentClasses M u (I ∪ B) := by
  intro i him
  let S := (I ∪ B).filter fun k ↦ u k = u i
  have hs : LinearIndepOn ℚ M (S : Set (Fin p)) := by
    obtain ⟨π, he⟩ := hπ (u i)
    apply linearIndepOn_finset_iff.mpr
    intro f hf
    have hE : ∑ k ∈ S, f k • E k = 0 := by
      rw [← map_zero π, ← hf, map_sum]
      apply sum_congr rfl
      intro k hk
      rw [map_smul, he k (mem_filter.mp hk).2]
    have hI : ∀ k ∈ S ∩ I, f k = 0 := by
      have hli : LinearIndepOn ℚ E ((S ∩ I : Finset _) : Set (Fin p)) :=
        hi.mono (fun _ hk ↦ (mem_inter.mp hk).2)
      apply linearIndepOn_finset_iff.mp hli f
      refine (sum_subset inter_subset_left ?_).trans hE
      intro k hk hnk
      have hkb : k ∈ B := (mem_union.mp (mem_filter.mp hk).1).resolve_left
        (fun hki ↦ hnk (mem_inter.mpr ⟨hk, hki⟩))
      simp [hz k hkb]
    have hB : ∀ k ∈ S ∩ B, f k = 0 := by
      have hli : LinearIndepOn ℚ M ((S ∩ B : Finset _) : Set (Fin p)) :=
        hb.mono (fun _ hk ↦ (mem_inter.mp hk).2)
      apply linearIndepOn_finset_iff.mp hli f
      refine (sum_subset inter_subset_left ?_).trans hf
      intro k hk hnk
      have hki : k ∈ I := (mem_union.mp (mem_filter.mp hk).1).resolve_right
        (fun hkb ↦ hnk (mem_inter.mpr ⟨hk, hkb⟩))
      simp [hI k (mem_inter.mpr ⟨hk, hki⟩)]
    intro k hk
    rcases mem_union.mp (mem_filter.mp hk).1 with hki | hkb
    · exact hI k (mem_inter.mpr ⟨hk, hki⟩)
    · exact hB k (mem_inter.mpr ⟨hk, hkb⟩)
  intro h
  apply hs.notMem_span (i := i) (mem_filter.mpr ⟨him, rfl⟩)
  refine Submodule.span_mono (Set.image_mono ?_) h
  exact fun _ h ↦ ⟨mem_filter.mpr ⟨h.1, h.2.2⟩, h.2.1⟩

/-- The structural rank estimate needs no effectiveness assumption on the scales. -/
theorem error_rank (hr : minor M r ≠ 0) (ha : RespectsExchange M u)
    (hz : ∀ j, E (r j) = 0)
    (hπ : ∀ a : ℚ, ∃ π : Vec ℚ n →ₗ[ℚ] Vec ℚ n, ∀ i, u i = a → π (M i) = E i) :
    E.rank + 1 ≤ (magnitudes M).card := by
  obtain ⟨I, hi, hcard⟩ := independent_rows E
  let B := univ.image r
  have hb : LinearIndepOn ℚ M (B : Set (Fin p)) := by
    simpa [B] using (linearIndepOn_range_iff (minor_injective hr) M).mpr (minor_ne_iff.mp hr)
  have he (i) (h : i ∈ B) : E i = 0 := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp h
    exact hz j
  have hd : Disjoint I B :=
    disjoint_left.mpr fun i hI hB ↦ hi.ne_zero hI (he i hB)
  have bound := count_magnitudes ha (independent_union hi hb he hπ) hr
    (fun j ↦ mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩))
  have hB : B.card = n := by simp [B, card_image_of_injective _ (minor_injective hr)]
  rw [card_union_of_disjoint hd, hcard, hB] at bound
  omega

end GroupOptimization.Regular
