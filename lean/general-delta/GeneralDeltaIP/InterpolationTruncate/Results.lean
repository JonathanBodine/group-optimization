import GeneralDeltaChallenges.InterpolationTruncate

/-! # Truncation and restoration of repeated columns -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair Function
open scoped Classical

/-- Keep every small class, and enough representatives of each larger
class to outnumber all possible errors on the selected rows. -/
theorem truncateExists_of_union (ub : UnionBound) : TruncateExists := by
  intro I J _ _ f R
  let pattern : I → Bits R := fun i j ↦ f j i
  let b := 2 * R.ncard + 1
  have select (z : Bits R) : ∃ A ⊆ pattern ⁻¹' {z}, A.ncard ≤ b ∧
      (A = pattern ⁻¹' {z} ∨ A.ncard = b) := by
    by_cases small : (pattern ⁻¹' {z}).ncard ≤ b
    · exact ⟨_, Set.Subset.rfl, small, Or.inl rfl⟩
    obtain ⟨A, sub, card⟩ := Set.exists_subset_card_eq (le_of_not_ge small)
    exact ⟨A, sub, card.le, Or.inr card⟩
  choose keep sub few full using select
  let A := ⋃ z ∈ (Set.univ : Set (Bits R)), keep z
  have inside (z) : keep z ⊆ A := Set.subset_biUnion_of_mem (Set.mem_univ z)
  refine ⟨A, ?_, ?_⟩
  · intro i out
    have card : (keep (pattern i)).ncard = b := by
      rcases full (pattern i) with eq | eq
      · exact (out (inside _ (eq.symm ▸ (show i ∈ pattern ⁻¹' {pattern i} from rfl)))).elim
      exact eq
    apply lt_of_lt_of_le (show 2*R.ncard < (keep (pattern i)).ncard by rw [card]; exact Nat.lt_succ_self _)
    refine Set.ncard_le_ncard ?_
    intro a ha
    have same : pattern a = pattern i := sub _ ha
    exact ⟨inside _ ha, fun j hj ↦ congrFun same.symm ⟨j, hj⟩⟩
  have count := ub Set.univ keep b (fun i _ ↦ few i)
  have card : (Set.univ : Set (Bits R)).ncard = 2^R.ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [card] at count
  exact count

/-- Outside the retained columns, read from a representative on which
all approximants are correct. A common coordinate map preserves the rank bound. -/
theorem restoreColumns_of_union (ub : UnionBound) : RestoreColumns := by
  rintro I J _ _ f R A k trunc ⟨V, rank, fitsV⟩
  choose! x mem close using fitsV
  let errors := fun j ↦ support (f j - x j) ∩ A
  let bad := ⋃ j ∈ R, errors j
  have few : bad.ncard ≤ 2 * R.ncard := by
    rw [mul_comm]
    exact ub R errors 2 close
  have select (i : I) : ∃ a, (i ∈ A → a = i) ∧ (i ∉ A → ∀ j ∈ R, f j i = x j a) := by
    by_cases hi : i ∈ A
    · exact ⟨i, fun _ ↦ rfl, fun no ↦ (no hi).elim⟩
    have fresh : ∃ a ∈ A, (∀ j ∈ R, f j i = f j a) ∧ a ∉ bad := by
      by_contra! covered
      have sub : {a ∈ A | ∀ j ∈ R, f j i = f j a} ⊆ bad := fun a h ↦ covered a h.1 h.2
      exact (trunc i hi).not_ge ((Set.ncard_le_ncard sub).trans few)
    obtain ⟨a, ha, same, clean⟩ := fresh
    refine ⟨a, fun yes ↦ (hi yes).elim, fun _ j hj ↦ (same j hj).trans ?_⟩
    by_contra miss
    exact clean (Set.mem_biUnion hj ⟨sub_ne_zero.mpr miss, ha⟩)
  choose π keep correct using select
  let L := Replication.read (ZMod 2) π
  refine ⟨V.map L, (Submodule.finrank_map_le _ _).trans rank, ?_⟩
  intro j hj
  refine ⟨L (x j), Submodule.mem_map_of_mem (mem j hj), le_trans ?_ (close j hj)⟩
  refine Set.ncard_le_ncard ?_
  rintro i ⟨hit, _⟩
  change f j i - x j (π i) ≠ 0 at hit
  by_cases hi : i ∈ A
  · rw [keep i hi] at hit
    exact ⟨hit, hi⟩
  exact (hit (sub_eq_zero.mpr (correct i hi j hj))).elim

end GroupOptimization.GeneralDeltaIP.Interpolation
