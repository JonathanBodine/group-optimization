import GeneralDeltaChallenges.Triangular
import GeneralDeltaIP.Cap.Presentation

/-!
# Rational bases adapted to the successive cycle supports

At each stage extend the independent set chosen at the preceding stage.
Extending once more on all labels produces a full basis without dropping
any of the witnesses to earlier spanning conditions.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Submodule Module

variable {ι : Type} {r k : ℕ} {A : Matrix (Fin r) ι ℤ} {L : Submodule ℚ (ι → ℚ)}

/-- Union of the supports of the first `n` words. -/
def initialSupport (x : Fin k → ι → ZMod 2) (n : ℕ) : Set ι :=
  {e | ∃ i, i.val < n ∧ x i e ≠ 0}

theorem initialSupport_mono (x : Fin k → ι → ZMod 2) : Monotone (initialSupport x) := by
  rintro _ _ h e ⟨i, hi, he⟩
  exact ⟨i, hi.trans_le h, he⟩

/-- The selected columns in each initial support span all columns there
over the rationals. No assumption of binary nonsingularity is imposed. -/
structure Adapted (A : Matrix (Fin r) ι ℤ)
    (x : Fin k → ι → ZMod 2) (I : Fin r → ι) : Prop where
  nonsingular : (A.submatrix id I).det ≠ 0
  covers : ∀ j : Fin k, ∀ e ∈ initialSupport x (j.val + 1),
    (A.map (Int.castRingHom ℚ)).col e ∈
      span ℚ (((A.map (Int.castRingHom ℚ)).col ∘ I) '' (I ⁻¹' initialSupport x (j.val + 1)))

private theorem extend_along_chain {V : Type} [AddCommGroup V] [Module ℚ V]
    (v : ι → V) (S : ℕ → Set ι) (hs : Monotone S) (n : ℕ) :
    ∃ B ⊆ S n, LinearIndepOn ℚ v B ∧ ∀ j < n,
      v '' S (j + 1) ⊆ span ℚ (v '' (B ∩ S (j + 1))) := by
  induction n with
  | zero => exact ⟨∅, Set.empty_subset _, linearIndepOn_empty ℚ v, by simp⟩
  | succ n ih =>
    obtain ⟨B, hb, hi, hc⟩ := ih
    obtain ⟨C, hC, hbc, hsp, hli⟩ :=
      exists_linearIndepOn_extension hi (hb.trans (hs (Nat.le_succ n)))
    refine ⟨C, hC, hli, ?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact (hc j h).trans (span_mono (Set.image_mono (Set.inter_subset_inter_left _ hbc)))
    · rwa [Set.inter_eq_left.mpr hC]

/-- An adapted basis exists for every finite sequence of words, including
the empty sequence and the rank-zero case. -/
theorem exists_adapted [Fintype ι] (h : Cap.Presents A L) (x : Fin k → ι → ZMod 2) :
    ∃ I, Adapted A x I := by
  classical
  let M := A.map (Int.castRingHom ℚ)
  obtain ⟨B, _, hb, hc⟩ :=
    extend_along_chain M.col (initialSupport x) (initialSupport_mono x) k
  obtain ⟨C, _, hbc, hsp, hi⟩ := exists_linearIndepOn_extension hb (Set.subset_univ _)
  rw [Set.image_univ] at hsp
  have he : span ℚ (Set.range (M.col ∘ (Subtype.val : C → ι))) =
      span ℚ (Set.range M.col) := by
    rw [Set.range_comp, Subtype.range_coe]
    exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr hsp)
  have hl : LinearIndependent ℚ (M.col ∘ (Subtype.val : C → ι)) := hi
  have hr : Fintype.card (Fin r) = Fintype.card C := by
    rw [← finrank_span_eq_card h.1, ← finrank_span_eq_card hl, he,
      ← M.rank_eq_finrank_span_cols, M.rank_eq_finrank_span_row]
  let a := Fintype.equivOfCardEq hr
  let I := (Subtype.val : C → ι) ∘ a
  refine ⟨I, ?_, ?_⟩
  · have hind : LinearIndependent ℚ (M.submatrix id I).col := hl.comp a a.injective
    have hn := ((isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp hind)).ne_zero
    apply Int.cast_ne_zero (α := ℚ) |>.mp
    rw [Int.cast_det]
    exact hn
  · intro j e he
    apply span_mono _ (hc j.val j.isLt (Set.mem_image_of_mem M.col he))
    rintro _ ⟨l, ⟨hl, hs⟩, rfl⟩
    obtain ⟨i, hi⟩ := a.surjective ⟨l, hbc hl⟩
    have hie : I i = l := congrArg Subtype.val hi
    exact ⟨i, show I i ∈ _ from hie.symm ▸ hs, congrArg M.col hie⟩

end GroupOptimization.GeneralDeltaIP.Triangular
