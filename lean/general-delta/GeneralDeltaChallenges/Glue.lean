import GeneralDeltaChallenges.Sum

/-! # Gluing on one edge or on a triangle (3c3fa9d82f1120de)

The markers are ordered, and the two inputs have disjoint label types.
Gluing imposes coordinate agreement before forgetting both sets of markers.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {ι κ μ : Type}
variable (U : Submodule (ZMod 2) (ι → ZMod 2)) (V : Submodule (ZMod 2) (κ → ZMod 2))

/-- Pairs of words agreeing on every marker. -/
def matching (a : μ → ι) (b : μ → κ) : Submodule (ZMod 2) (ι ⊕ κ → ZMod 2) :=
  directSum U V ⊓ LinearMap.ker
    (Replication.read (ZMod 2) (Sum.inl ∘ a) - Replication.read (ZMod 2) (Sum.inr ∘ b))

/-- Remove the markers from an agreeing pair. -/
def glue (a : μ → ι) (b : μ → κ) :
    Submodule (ZMod 2) ((↥(Set.range a)ᶜ ⊕ ↥(Set.range b)ᶜ) → ZMod 2) :=
  Replication.copies (matching U V a b) (Sum.map Subtype.val Subtype.val)

/-- On a non-loop the one-coordinate projection is the full binary field. -/
def Nonloop (i : ι) : Prop := ∀ x, ∃ u ∈ U, u i = x

/-- The projection on the ordered triple is exactly the binary even plane. -/
def Triangle (a : Fin 3 → ι) : Prop :=
  Function.Injective a ∧ ∀ x y z : ZMod 2,
    (∃ u ∈ U, u (a 0) = x ∧ u (a 1) = y ∧ u (a 2) = z) ↔ z = x + y

def EdgeGluing : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (U : Submodule (ZMod 2) (ι → ZMod 2)) (V : Submodule (ZMod 2) (κ → ZMod 2))
    (i : ι) (j : κ), Regular U → Regular V → Nonloop U i → Nonloop V j →
      Regular (glue U V (fun _ : Unit ↦ i) (fun _ ↦ j))

def TriangleGluing : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (U : Submodule (ZMod 2) (ι → ZMod 2)) (V : Submodule (ZMod 2) (κ → ZMod 2))
    (a : Fin 3 → ι) (b : Fin 3 → κ), Regular U → Regular V → Triangle U a → Triangle V b →
      Regular (glue U V a b)

end GroupOptimization.GeneralDeltaIP.Binary
