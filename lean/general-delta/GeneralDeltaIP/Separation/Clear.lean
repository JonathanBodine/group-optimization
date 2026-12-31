import GeneralDeltaChallenges.Separation
import GeneralDeltaIP.OddChart.Basic
import GeneralDeltaIP.Binary.Metric

/-! # Clearing the private coordinates on both shores

Independent private words realize every pair of assignments. Rank–nullity
therefore gives the same dimension after clearing in both fields. Reduction
of an integral cleared word then gives equality of the two binary spaces.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Separation

open Module Replication Saturation

variable {X Y K : Type} [Field K] {p q t : ℕ}

theorem reads_of_chart {U : Submodule ℚ (X → ℚ)} {I : Fin p → X}
    (hi : OddChart.At U I) :
    U.map (read ℚ I) = ⊤ ∧ (modTwo U).map (read (ZMod 2) I) = ⊤ := by
  obtain ⟨A, hp, he, hx, _⟩ := hi
  constructor
  · apply OddChart.read_onto_of_rows
    intro i
    refine ⟨A.row i, ?_, ?_⟩
    · rw [← he]
      exact Submodule.subset_span ⟨i, rfl⟩
    · intro j
      change A.submatrix id I i j = _
      rw [hp, Matrix.one_apply]
  · apply OddChart.read_onto_of_rows
    intro i
    obtain ⟨x, hm, _, hu⟩ := hx i
    exact ⟨x, hm, hu⟩

theorem read_private (U : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y)
    (hi : (left U).map (read K I) = ⊤) (hj : (right U).map (read K J) = ⊤) :
    U.map (read K (Sum.map I J)) = ⊤ := by
  apply top_unique
  intro v _
  have hl : v ∘ Sum.inl ∈ (left U).map (read K I) := by rw [hi]; exact Submodule.mem_top
  have hr : v ∘ Sum.inr ∈ (right U).map (read K J) := by rw [hj]; exact Submodule.mem_top
  obtain ⟨x, hx, he⟩ := hl
  obtain ⟨y, hy, hf⟩ := hr
  refine ⟨leftIn K X Y x + rightIn K X Y y, U.add_mem hx hy, ?_⟩
  funext i
  cases i with
  | inl a =>
    change x (I a) + 0 = _
    exact (add_zero _).trans (congrFun he a)
  | inr b =>
    change 0 + y (J b) = _
    exact (zero_add _).trans (congrFun hf b)

theorem modTwo_cleared_le (L : Submodule ℚ (X ⊕ Y → ℚ)) (I : Fin p → X) (J : Fin q → Y) :
    modTwo (cleared L I J) ≤ cleared (modTwo L) I J := by
  intro x hx
  obtain ⟨z, ⟨hz, hk⟩, rfl⟩ := mem_modTwo.mp hx
  refine ⟨mem_modTwo.mpr ⟨z, hz, rfl⟩, LinearMap.mem_ker.mpr ?_⟩
  funext i
  have he : (z (Sum.map I J i) : ℚ) = 0 := congrFun (LinearMap.mem_ker.mp hk) i
  change (z (Sum.map I J i) : ZMod 2) = 0
  rw [Int.cast_eq_zero.mp he, Int.cast_zero]

variable [Fintype X] [Fintype Y]

theorem finrank_cleared (U : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y)
    (ht : finrank K U = p + q + t)
    (hi : (left U).map (read K I) = ⊤) (hj : (right U).map (read K J) = ⊤) :
    finrank K (cleared U I J) = t := by
  have h := Binary.finrank_map_add_finrank_inf_ker U (read K (Sum.map I J))
  rw [read_private U I J hi hj, finrank_top, finrank_pi, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, ht] at h
  exact Nat.add_left_cancel h

theorem clear (L : Submodule ℚ (X ⊕ Y → ℚ)) (I : Fin p → X) (J : Fin q → Y)
    (h : Exact L) (_hp : finrank ℚ (left L) = p) (_hq : finrank ℚ (right L) = q)
    (ht : finrank ℚ L = p + q + t) (hI : OddChart.At (left L) I) (hJ : OddChart.At (right L) J) :
    finrank ℚ (cleared L I J) = t ∧ modTwo (cleared L I J) = cleared (modTwo L) I J := by
  obtain ⟨hi, hi'⟩ := reads_of_chart hI
  obtain ⟨hj, hj'⟩ := reads_of_chart hJ
  rw [h.1] at hi'
  rw [h.2] at hj'
  have hd := finrank_cleared L I J ht hi hj
  refine ⟨hd, Submodule.eq_of_le_of_finrank_eq (modTwo_cleared_le L I J) ?_⟩
  rw [finrank_modTwo, hd, finrank_cleared _ I J ((finrank_modTwo L).trans ht) hi' hj']

end GroupOptimization.GeneralDeltaIP.Separation
