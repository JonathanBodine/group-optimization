import GeneralDeltaIP.CriticalSpacing.Difference
import GeneralDeltaIP.CutHeight.Order

/-! # Clipping a critical switch to a height window

A switched class has constant height, and each scope meeting that
class lies strictly within the window. Clipping preserves the choice
sets on such scopes. Elsewhere the two clipped patterns coincide.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CriticalSpacing

open Finset CutSystem
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x : V} {h : V → ℝ} {L : ℕ}

def clip (h : V → ℝ) (L : ℕ) (x : V) (X : Finset V) : Finset V :=
  (X ∪ above h (h x + (L + 1))) ∩ above h (h x - (L + 1))

theorem clip_mem (height : D.Height h L) (x : V) (hx : X ∈ D.L) : clip h L x X ∈ D.L :=
  meet_mem (join_mem hx (height.1 _)) (height.1 _)

private theorem agree {z : V} (near : |h z - h x| ≤ (L : ℝ)) :
    z ∈ clip h L x X ↔ z ∈ X := by
  have pair := abs_le.mp near
  have lt : ¬ h x + (L + 1 : ℝ) ≤ h z := by linarith
  have le : h x - (L + 1 : ℝ) ≤ h z := by linarith
  simp [clip, mem_above, lt, le]

private theorem equal_height (height : D.Height h L) {z : V}
    (rel : D.Implies x z ∧ D.Implies z x) : h z = h x :=
  le_antisymm
    (mem_above.mp (rel.2 _ (height.1 (h z)) (mem_above.mpr le_rfl)))
    (mem_above.mp (rel.1 _ (height.1 (h x)) (mem_above.mpr le_rfl)))

private theorem tables (height : D.Height h L) (hx : X ∈ D.L) (hy : Y ∈ D.L)
    (sub : X ⊆ Y) (rel : ∀ y ∈ Y \ X, D.Implies x y ∧ D.Implies y x) (i : I) :
    (D.A i X = D.A i (clip h L x X) ∧ D.A i Y = D.A i (clip h L x Y)) ∨
    (D.A i X = D.A i Y ∧ D.A i (clip h L x X) = D.A i (clip h L x Y)) := by
  by_cases hit : ∃ y ∈ D.scope i, y ∈ Y \ X
  · obtain ⟨y, mem, diff⟩ := hit
    have keep (Z) (hz : Z ∈ D.L) : D.A i Z = D.A i (clip h L x Z) := by
      apply D.depends i Z hz _ (clip_mem height x hz)
      ext z
      rw [mem_inter, mem_inter]
      by_cases inS : z ∈ D.scope i
      · have near := height.2 i z inS y mem
        rw [equal_height height (rel y diff)] at near
        rw [agree near]
      simp [inS]
    exact Or.inl ⟨keep _ hx, keep _ hy⟩
  have same (z) (hz : z ∈ D.scope i) : z ∈ X ↔ z ∈ Y :=
    ⟨fun h ↦ sub h, fun h ↦ by_contra fun no ↦ hit ⟨z, hz, mem_sdiff.mpr ⟨h, no⟩⟩⟩
  right
  constructor
  · apply D.depends i X hx Y hy
    ext z
    by_cases hz : z ∈ D.scope i
    · simp [hz, same z hz]
    simp [hz]
  apply D.depends i _ (clip_mem height x hx) _ (clip_mem height x hy)
  ext z
  by_cases hz : z ∈ D.scope i
  · simp [clip, hz, same z hz]
  simp [hz]

variable [Fintype I]

theorem effective_clip (height : D.Height h L) (crit : D.Critical x) :
    ∃ Z, clip h L x Z ∈ D.L ∧ D.Effective (clip h L x Z) := by
  obtain ⟨X, hx, Y, hy, sub, _, rel, diff⟩ := crit
  rcases retain hx hy (clip_mem height x hx) diff (tables height hx hy sub rel) with p|p
  · exact ⟨X, clip_mem height x hx, p⟩
  exact ⟨Y, clip_mem height x hy, p⟩

end GroupOptimization.GeneralDeltaIP.Packing.CriticalSpacing
