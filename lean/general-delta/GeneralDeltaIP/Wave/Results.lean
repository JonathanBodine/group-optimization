import GeneralDeltaIP.Wave.Intervals

/-! # Peeling by a common radius around the centers -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Wave
open scoped Classical

variable {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}

/-- The chosen center depends only on the set of balls containing the vertex. -/
private def chosen (R : Roads G A a g) (D : Finset V) (x : V) : Prop :=
  ∃ h : D.Nonempty, R.color (Classical.choose h) x = true

theorem wave : Wave := by
  intro V _ G A a g R C sub nn t lt
  let B := A.filter fun x ↦ ¬ R.marked C t x ∧ ¬ (R.balls C t x).Nonempty
  let S := A.filter fun x ↦ (R.marked C t x ∧ a x < 0) ∨
    (¬ R.marked C t x ∧ chosen R (R.balls C t x) x)
  refine ⟨B, S, ⟨filter_subset _ _, filter_subset _ _, ?_, ?_, ?_⟩, ?_⟩
  · intro x sx y sy edge
    obtain ⟨hx, left⟩ := mem_filter.mp sx
    obtain ⟨hy, right⟩ := mem_filter.mp sy
    rcases left with ⟨mx, neg⟩ | ⟨nx, h, col⟩
    · obtain ⟨my, pos⟩ := marked_neighbor sub nn hx hy edge mx neg
      exact right.elim (fun k ↦ pos.not_gt k.2) (fun k ↦ k.1 my)
    rcases right with ⟨my, neg⟩ | ⟨ny, pick⟩
    · exact nx (marked_neighbor sub nn hy hx (G.sym edge) my neg).1
    rw [← balls_eq sub hx hy edge nx ny] at pick
    obtain ⟨_, col'⟩ := pick
    exact color_ne sub lt hx hy edge nx ny (Classical.choose_spec h) (col.trans col'.symm)
  · intro x sx y by' edge
    obtain ⟨hx, left⟩ := mem_filter.mp sx
    obtain ⟨hy, ny, empty⟩ := mem_filter.mp by'
    rcases left with ⟨mx, neg⟩ | ⟨nx, h, _⟩
    · exact ny (marked_neighbor sub nn hx hy edge mx neg).1
    exact empty (balls_eq sub hx hy edge nx ny ▸ h)
  · intro x hx y hy edge free
    by_cases mx : R.marked C t x
    · by_cases neg : a x < 0
      · exact .inr (.inl (mem_filter.mpr ⟨hx, .inl ⟨mx, neg⟩⟩))
      have both : ¬ (0 ≤ a y ∨ ¬ R.marked C t y) :=
        fun h ↦ free (.inl ⟨le_of_not_gt neg, mx, h⟩)
      push Not at both
      exact .inr (.inr (mem_filter.mpr ⟨hy, .inl ⟨both.2, both.1⟩⟩))
    by_cases my : R.marked C t y
    · have neg : a y < 0 := lt_of_not_ge fun pos ↦ free (.inr ⟨pos, my, .inr mx⟩)
      exact .inr (.inr (mem_filter.mpr ⟨hy, .inl ⟨my, neg⟩⟩))
    have eq := balls_eq sub hx hy edge mx my
    by_cases h : (R.balls C t x).Nonempty
    · have diff := color_ne sub lt hx hy edge mx my (Classical.choose_spec h)
      by_cases col : R.color (Classical.choose h) x = true
      · exact .inr (.inl (mem_filter.mpr ⟨hx, .inr ⟨mx, h, col⟩⟩))
      refine .inr (.inr (mem_filter.mpr ⟨hy, .inr ⟨my, ?_⟩⟩))
      rw [← eq]
      refine ⟨h, ?_⟩
      by_contra other
      rw [Bool.not_eq_true] at col other
      exact diff (col.trans other.symm)
    exact .inl ⟨mem_filter.mpr ⟨hx, mx, h⟩, mem_filter.mpr ⟨hy, my, eq ▸ h⟩⟩
  · intro x hx z hz
    have empty := (mem_filter.mp hx).2.2
    by_contra! close
    exact empty ⟨z, mem_filter.mpr ⟨hz, by omega⟩⟩

end GroupOptimization.GeneralDeltaIP.Stable
