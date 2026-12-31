import GeneralDeltaChallenges.MarkLayout
import GeneralDeltaIP.MarkStar.Results

/-! # Decoding the exterior of one block

In the star case a simultaneous toggle of all exterior values is free.
Decoding then recovers the augmented projection by a star-to-triangle move.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark.Layers

open Binary Wing

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {D : Set ι} {g : Ports ι} {b : Bool}

/-- The interior readings come from a word of B, and the exterior
decodes to its boundary. -/
def Describes (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) (g : Ports ι)
    (b : Bool) (W : Submodule (ZMod 2) (D ⊕ Fin 3 → ZMod 2)) : Prop :=
  ∀ x, x ∈ W ↔ ∃ y ∈ B, (∀ j : D, y j = x (.inl j)) ∧
    ∀ j, g j y = decode b (x ∘ Sum.inr) j

theorem parity (bd : Boundary B D g) {y : ι → ZMod 2} (hy : y ∈ B) :
    g 2 y = g 0 y + g 1 y :=
  bd.triangle.relation (x := mark D g y) ⟨y,hy,rfl⟩

theorem Describes.augment [Fintype ι] (bd : Boundary B D g)
    {W : Submodule (ZMod 2) (D ⊕ Fin 3 → ZMod 2)} (h : Describes B D g b W)
    (reg : Regular W) : Augments B D := by
  classical
  refine ⟨g,bd,?_⟩
  cases b with
  | false =>
    have eq : B.map (mark D g) = W := by
      ext x
      rw [h x]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y,hy,fun _ ↦ rfl,fun _ ↦ rfl⟩
      rintro ⟨y,hy,a,z⟩
      exact ⟨y,hy,funext (Sum.rec a z)⟩
    rwa [eq]
  | true =>
    have free : Sum.elim (0 : D → ZMod 2) (1 : Fin 3 → ZMod 2) ∈ W := by
      refine (h _).mpr ⟨0,B.zero_mem,fun _ ↦ rfl,fun j ↦ ?_⟩
      rw [map_zero]
      change 0 = differences 1 j
      fin_cases j <;> decide
    have eq : B.map (mark D g) = W.map (deltaMap D) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        let z : Fin 3 → ZMod 2 := ![0,g 0 y,g 1 y]
        let w := Sum.elim (restrictCoords (ZMod 2) D y) z
        have read (j) : g j y = decode true (w ∘ Sum.inr) j := by
          fin_cases j
          · exact (zero_add _).symm
          · exact (zero_add _).symm
          · exact parity bd hy
        refine ⟨w,(h _).mpr ⟨y,hy,fun _ ↦ rfl,read⟩,?_⟩
        funext i
        cases i with
        | inl i => rfl
        | inr j => exact (read j).symm
      rintro ⟨w,hw,rfl⟩
      obtain ⟨y,hy,a,z⟩ := (h _).mp hw
      exact ⟨y,hy,funext (Sum.rec a z)⟩
    rw [eq]
    exact starToTriangle W reg free

end GroupOptimization.GeneralDeltaIP.Mark.Layers
