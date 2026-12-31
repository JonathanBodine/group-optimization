import GeneralDeltaChallenges.InterpolationPetals
import GeneralDeltaIP.InterpolationCounts.Results

/-! # Selecting distinct rows with a common approximant -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair Module Function
open scoped Classical

theorem fiber : Fiber := by
  intro I J _ _ D g m n few many
  let F := fun a ↦ {j ∈ D | g j = a}
  by_cases big : ∃ a ∈ g '' D, n < (F a).ncard
  · obtain ⟨a, _, size⟩ := big
    exact ⟨F a, fun _ h ↦ h.1, size, fun _ hi _ hj ↦ hi.2.trans hj.2.symm⟩
  push Not at big
  have cover : D ⊆ ⋃ a ∈ g '' D, F a :=
    fun j hj ↦ Set.mem_biUnion (Set.mem_image_of_mem g hj) ⟨hj, rfl⟩
  exact (many.not_ge ((Set.ncard_le_ncard cover).trans
    ((unionBound _ F n big).trans (Nat.mul_le_mul_right n few)))).elim

/-- Keep one row from each class of identical rows before grouping by
the approximant. Rank bounds the number retained from below. -/
theorem largePetals_of_disjoint (dis : DisjointErrors) : LargePetals := by
  rintro I J _ _ f D k n ⟨V, rank, edit⟩ many
  choose rep mem value using fun z : f '' D ↦ (show ∃ j ∈ D, f j = z.val from z.property)
  let L := Set.range rep
  have sub : L ⊆ D := Set.range_subset_iff.mpr mem
  have inj : Set.InjOn f L := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ eq
    exact congrArg rep (Subtype.ext ((value x).symm.trans (eq.trans (value y))))
  have full : f '' D ⊆ f '' L := fun _ hx ↦
    ⟨_, Set.mem_range_self (⟨_, hx⟩ : f '' D), value _⟩
  have large : 2^k * manyRows n < L.ncard := by
    unfold rows at many
    exact many.trans_le ((finrank_span_le_ncard _ (Set.toFinite _)).trans
      ((Set.ncard_le_ncard full).trans Set.ncard_image_le))
  choose! g inside small using edit
  have few : (g '' L).ncard ≤ 2^k := by
    have images : g '' L ⊆ (V : Set (Bits I)) := by
      rintro _ ⟨i, hi, rfl⟩
      exact inside i (sub hi)
    apply (Set.ncard_le_ncard images).trans
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
      ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  obtain ⟨S, sl, size, same⟩ := fiber L g _ _ few large
  obtain ⟨i, hi⟩ := (Set.ncard_pos S.toFinite).mp (Nat.zero_lt_of_lt size)
  have near (j) (hj : j ∈ S) : wt (f j - g i) ≤ 2 := by
    rw [same i hi j hj]
    exact small j (sub (sl hj))
  obtain ⟨R, rs, bound, rest⟩ := dis f S (g i) n (inj.mono sl) near size
  exact ⟨R, rs.trans (sl.trans sub), bound, rest⟩

end GroupOptimization.GeneralDeltaIP.Interpolation
