import GeneralDeltaChallenges.ForestSector
import GeneralDeltaIP.Descent.Basic

/-! # Combining the rows on the two sides of a star separation -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open StarRepair Binary
open scoped Classical

private theorem section_of_rows {E V : Type} {P : Set E} {M : V → E → ℚ} {X : V → P → ℚ}
    (read : ∀ v, restrictCoords ℚ P (M v) = X v)
    (split : ∀ v, X v = 0 ∨ restrictCoords ℚ Pᶜ (M v) = 0) :
    generated X ≤ sectionSpace (generated M) P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  rcases split v with zero|off
  · rw [zero]
    exact Submodule.zero_mem _
  exact mem_sectionSpace.mpr ⟨M v,Submodule.subset_span ⟨v,rfl⟩,off,read v⟩

theorem patch_sides {V E : Type} {a z : E → V} {S : Finset V} {P : Set E}
    {X : V → P → ℚ} {Y : V → ↥(Pᶜ) → ℚ} (sep : Separate (star a z) S P)
    (left : Marked (a ∘ Subtype.val) (z ∘ Subtype.val) S X)
    (right : Marked (a ∘ Subtype.val) (z ∘ Subtype.val) S Y)
    (M : V → E → ℚ) (hl : ∀ v (e : P), M v e.val = X v e)
    (hr : ∀ v (e : ↥(Pᶜ)), M v e.val = Y v e) :
    Marked a z S M ∧ generated M = cutSum P (generated X) (generated Y) := by
  have l (v) : restrictCoords ℚ P (M v) = X v := by
    funext e
    exact hl v e
  have r (v) : restrictCoords ℚ Pᶜ (M v) = Y v := by
    funext e
    exact hr v e
  have mark : Marked a z S M := by
    intro v e
    by_cases h : e ∈ P
    · rw [show M v e = X v ⟨e,h⟩ from hl v ⟨e,h⟩]
      exact left v ⟨e,h⟩
    rw [show M v e = Y v ⟨e,h⟩ from hr v ⟨e,h⟩]
    exact right v ⟨e,h⟩
  have split (v) : X v = 0 ∨ Y v = 0 := by
    by_cases hv : v ∈ S
    · left
      funext e
      simpa [hv] using left v e
    rcases sep v hv with hl|hr
    · right
      funext e
      have off : e.val ∉ star a z v := fun hit ↦ e.property (hl hit)
      rw [← r]
      simpa [off] using mark v e.val
    left
    funext e
    have off : e.val ∉ star a z v := fun hit ↦ hr hit e.property
    rw [← l]
    simpa [off] using mark v e.val
  refine ⟨mark,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    apply mem_cutSum.mpr
    rw [l,r]
    exact ⟨Submodule.subset_span ⟨v,rfl⟩,Submodule.subset_span ⟨v,rfl⟩⟩
  have lx := section_of_rows l (fun v ↦ by rw [r]; exact split v)
  have ry := section_of_rows r (fun v ↦ by rw [compl_compl,l]; exact (split v).symm)
  intro w hw
  obtain ⟨x,y⟩ := mem_cutSum.mp hw
  exact cutSum_sectionSpace_le (generated M) P (mem_cutSum.mpr ⟨lx x,ry y⟩)

theorem patch : Patch := by
  intro V E _ _ a z S P X Y sep left right
  let M (v : V) (e : E) := if h : e ∈ P then X v ⟨e,h⟩ else Y v ⟨e,h⟩
  exact ⟨M,patch_sides sep left right M (fun _ e ↦ dite_eq_left e.property)
    (fun _ e ↦ dite_eq_right e.property)⟩

end GroupOptimization.GeneralDeltaIP.ForestLift
