import GeneralDeltaChallenges.MarkNetwork

/-! # Reading the six labels of each group from independent potentials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {n : ℕ}

def voltage (star : Bool) (a : Fin 3 → ZMod 2) (z : ZMod 2) : Fin 3 → ZMod 2 :=
  if star then fun j ↦ a j + z else differences a

/-- If cog is true the physical target is a star, otherwise a cycle.
The two centers, when present, may receive their own potentials. -/
def Paints (cog : Bool) (b : Fin n → Bool)
    (U : Submodule (ZMod 2) (Panel n → ZMod 2)) : Prop :=
  ∀ x, x ∈ U ↔ ∀ i, ∃ (a : Fin 3 → ZMod 2) (u z : ZMod 2),
    (∀ j, x (i,.inl j) = voltage cog a u j) ∧
    (∀ j, x (i,.inr j) = voltage (b i) a z j)

def ReadPaint : Prop :=
  ∀ {n : ℕ} (cog : Bool) (b : Fin n → Bool)
    (U : Submodule (ZMod 2) (Panel n → ZMod 2)), Paints cog b U →
    (if cog then dual U else U) = shape (fun i ↦ xor cog (b i))

def DualPanel : Prop :=
  ∀ {ι : Type} [Fintype ι] {n : ℕ} (V : Submodule (ZMod 2) (ι → ZMod 2))
    (H : Set ι) (r f : Fin n → Fin 3 → ι),
    Injective (labels r f) → (∀ x, labels r f x ∉ H) →
      dual (panel V H r f) = panel (dual V) (H ∪ Set.range (labels r f))ᶜ r f

end GroupOptimization.GeneralDeltaIP.Mark
