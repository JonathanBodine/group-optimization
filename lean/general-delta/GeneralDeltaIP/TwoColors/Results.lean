import GeneralDeltaChallenges.Bias
import GeneralDeltaIP.Wave.Intervals

/-! # Peeling with both colors of the unmarked region -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Wave
open scoped Classical

variable {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}

private def colored (R : Roads G A a g) (D : Finset V) (x : V) (d : Bool) : Prop :=
  ∃ h : D.Nonempty, R.color (Classical.choose h) x = d

/-- A marked negative vertex is selected twice, a marked nonnegative
vertex never, and an unmarked vertex outside the remainder exactly once. -/
theorem twoColors : TwoColors := by
  intro V _ G U A a g R C sub nn guard t lt
  let B := A.filter fun x ↦ ¬ R.marked C t x ∧ ¬ (R.balls C t x).Nonempty
  let S (d : Bool) := A.filter fun x ↦ (R.marked C t x ∧ a x < 0) ∨
    (¬ R.marked C t x ∧ colored R (R.balls C t x) x d)
  refine ⟨B, S, filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro x xu y by' edge neg
    obtain ⟨hy, ny, empty⟩ := mem_filter.mp by'
    have hx := guard x xu y hy edge neg
    have nx : ¬ R.marked C t x := fun mx ↦ ny (marked_neighbor sub nn hx hy edge mx neg).1
    exact mem_filter.mpr ⟨hx, nx, by rw [balls_eq sub hx hy edge nx ny]; exact empty⟩
  · intro x hx z hz
    have empty := (mem_filter.mp hx).2.2
    by_contra! close
    exact empty ⟨z, mem_filter.mpr ⟨hz, by omega⟩⟩
  · intro d
    refine ⟨?_, ?_, ?_⟩
    · intro x sx
      obtain ⟨hx, pick⟩ := mem_filter.mp sx
      refine mem_sdiff.mpr ⟨hx, fun bx ↦ ?_⟩
      obtain ⟨_, nx, empty⟩ := mem_filter.mp bx
      rcases pick with ⟨mx, _⟩ | ⟨_, h, _⟩
      · exact nx mx
      exact empty h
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
  · intro x
    by_cases hx : x ∈ A
    · by_cases mx : R.marked C t x
      · by_cases neg : a x < 0 <;> simp [bit, S, B, Roads.bias, hx, mx, neg]
      by_cases h : (R.balls C t x).Nonempty
      · have eq (d : Bool) : colored R (R.balls C t x) x d ↔ R.color (Classical.choose h) x = d :=
          ⟨fun ⟨_, hd⟩ ↦ hd, fun hd ↦ ⟨h, hd⟩⟩
        have bx : x ∉ B := fun hb ↦ (mem_filter.mp hb).2.2 h
        cases col : R.color (Classical.choose h) x <;> simp [bit, S, Roads.bias, hx, mx, bx, eq, col]
      have miss (d : Bool) : ¬ colored R (R.balls C t x) x d := fun ⟨e, _⟩ ↦ h e
      have bx : x ∈ B := mem_filter.mpr ⟨hx, mx, h⟩
      simp [bit, S, Roads.bias, hx, mx, bx, miss]
    simp [bit, S, B, Roads.bias, hx]

end GroupOptimization.GeneralDeltaIP.Stable
