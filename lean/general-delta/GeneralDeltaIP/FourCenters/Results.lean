import GeneralDeltaChallenges.OddCenters
import GeneralDeltaIP.OddWalks.Basic

/-! # Covering a walk by balls of radius one quarter of its length -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}

/-- Scan the walk backwards, adding a center when the preceding one is too
far away. Each new center consumes at least g+1 units of quadrupled length.
The distance to the current center records the unused part. -/
private theorem cover_walk (R : Roads G A a g) {x y : V} {b : Bool} {n : ℕ}
    (w : Walk G A a x y b n) :
    ∃ B : Finset V, B ⊆ A ∧ Walk G B a x y b n ∧
      ∃ C : Finset V, C ⊆ A ∧ (∀ u ∈ B, ∃ v ∈ C, 4 * R.dist v u ≤ g) ∧
        ∃ v ∈ C, C.card * (g+1) + 4 * R.dist v x ≤ 4*n + (g+1) := by
  have self (t : V) (ht : t ∈ A) : R.dist t t = 0 := Nat.eq_zero_of_le_zero (R.le (.nil ht))
  induction w with
  | @nil x hx =>
    refine ⟨{x}, singleton_subset_iff.mpr hx, .nil (mem_singleton_self _),
      {x}, singleton_subset_iff.mpr hx, ?_, x, mem_singleton_self _, ?_⟩
    · intro u hu
      rw [mem_singleton.mp hu]
      exact ⟨x, mem_singleton_self _, by simp [self x hx]⟩
    · simp [self x hx]
  | @step x y z b l hx edge tail ih =>
    obtain ⟨B, sub, walk, C, inside, cover, v, hv, cost⟩ := ih
    refine ⟨insert x B, insert_subset_iff.mpr ⟨hx, sub⟩,
      .step (mem_insert_self _ _) edge (walk.mono (subset_insert _ _)), ?_⟩
    have step := R.step v (inside hv) x hx y tail.start edge
    by_cases near : 4 * R.dist v x ≤ g
    · refine ⟨C, inside, ?_, v, hv, by omega⟩
      intro u hu
      rcases mem_insert.mp hu with rfl | old
      · exact ⟨v, hv, near⟩
      exact cover u old
    · refine ⟨insert x C, insert_subset_iff.mpr ⟨hx, inside⟩, ?_, x, mem_insert_self _ _, ?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl | old
        · exact ⟨_, mem_insert_self _ _, by simp [self _ hx]⟩
        obtain ⟨t, ht, hdist⟩ := cover u old
        exact ⟨t, mem_insert_of_mem ht, hdist⟩
      · have extra := Nat.mul_le_mul_right (g+1) (card_insert_le x C)
        rw [Nat.add_mul, one_mul] at extra
        rw [self x hx]
        omega

theorem fourCenters : FourCenters := by
  intro V _ G A a g _ x w R
  obtain ⟨B, sub, walk, C, inside, cover, v, _, cost⟩ := cover_walk R w
  obtain ⟨n, odd⟩ := walk.change 0
  refine ⟨C, B, inside, ?_, sub, ⟨x, n, odd⟩, cover⟩
  by_contra! large
  have lower := Nat.mul_le_mul_right (g+1) (show 5 ≤ C.card from large)
  omega

end GroupOptimization.GeneralDeltaIP.Stable
