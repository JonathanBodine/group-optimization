import GeneralDeltaChallenges.GridReserved
import GeneralDeltaIP.GridSample.Results
import GeneralDeltaIP.GridSeal.Results

/-! # Extending a family of reserved circuits -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P : Set (Set E)}
    {D B C : Set E} {d m : ℕ}

theorem Reserved.empty (U : Space E) (m d : ℕ) : Reserved U ∅ ∅ m d := by
  constructor
  · constructor <;> simp
  all_goals simp

/-- Further deletion cannot increase the order of an old cut. -/
theorem cut_free_union (U : Space E) (D B X : Set E) :
    cutOrder (free U (D ∪ B)) X ≤ cutOrder (free U D) X := by
  rw [free,free,cutOrder_dual,cutOrder_dual,center_union]
  exact Capacity.cut_pin _ _ _

theorem Reserved.extend (res : Reserved U P D m d) (c : Circuit U C)
    (away : Disjoint (D ∪ ⋃₀ P) C) (big : m < C.ncard)
    (off : Disjoint (D ∪ (C ∪ ⋃₀ P)) B)
    (joint : cutOrder (free U (D ∪ B)) (C ∪ ⋃₀ P) ≤ d) :
    Reserved U (insert C P) (D ∪ B) m d := by
  have old : Disjoint C (⋃₀ P) := away.symm.mono_right Set.subset_union_right
  have pair (A : Set E) (a : A ∈ P) := old.mono_right (Set.subset_sUnion_of_mem a)
  have sep : Disjoint D (C ∪ ⋃₀ P) := Set.disjoint_union_right.mpr
    ⟨away.mono_left Set.subset_union_left,res.off⟩
  constructor
  · constructor
    · rintro A (rfl|a)
      · exact c.nonempty
      exact res.nonempty A a
    rintro A (rfl|a) F (rfl|f) ne
    · exact (ne rfl).elim
    · exact pair F f
    · exact (pair A a).symm
    exact res.apart A a F f ne
  · rw [Set.sUnion_insert]
    exact Set.disjoint_union_left.mpr ⟨sep,off.symm.mono_right Set.subset_union_right⟩
  · rintro A (rfl|a)
    · exact c
    exact res.circuit A a
  · rintro A (rfl|a)
    · exact big
    exact res.big A a
  · rwa [Set.sUnion_insert]
  rintro A (eq|a)
  · subst A
    have diff : (C ∪ ⋃₀ P) \ (⋃₀ P) = C := by
      ext i
      have : i ∈ C → i ∉ ⋃₀ P := fun h ↦ Set.disjoint_left.mp old h
      simp only [Set.mem_sdiff,Set.mem_union]
      tauto
    have bound := cutOrder_diff_le (free U (D ∪ B)) (C ∪ ⋃₀ P) (⋃₀ P)
    rw [diff] at bound
    have prior := (cut_free_union U D B (⋃₀ P)).trans res.joint
    omega
  exact (cut_free_union U D B A).trans (res.localCut A a)

end GroupOptimization.GeneralDeltaIP.Grid
