import GeneralDeltaChallenges.MosaicCone
import GeneralDeltaIP.GridRead.Results

/-! # A coordinate minor of a graphic space is graphic -/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Grid Clique Relations
open scoped Classical

/-- Represent each quotient vertex by its values under all potentials
that respect the pins. These signatures identify the two ends of every
pinned edge, and each admissible potential is a coordinate evaluation. -/
theorem graphicMinor : GraphicMinor := by
  rintro E I _ _ _ X ⟨V,_,a,b,rfl⟩ minor
  obtain ⟨P,f,_,_,rfl⟩ := (readMinor _ _).mp minor
  let D := {u : Bits V // ∀ i ∈ P, cuts a b u i = 0}
  let q : V → Bits D := fun v u ↦ u.val v
  have same (i) (hi : i ∈ P) : q (a i) = q (b i) := by
    funext u
    exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ (u.property i hi)
  refine ⟨Bits D,inferInstance,q ∘ a ∘ f,q ∘ b ∘ f,?_⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    exact ⟨fun v ↦ v (⟨u,zero⟩ : D),rfl⟩
  rintro ⟨g,rfl⟩
  refine ⟨_,⟨g ∘ q,rfl⟩,?_,rfl⟩
  intro i hi
  change g (q (a i)) + g (q (b i)) = 0
  rw [same i hi,CharTwo.add_self_eq_zero]

end GroupOptimization.GeneralDeltaIP.Mosaic
