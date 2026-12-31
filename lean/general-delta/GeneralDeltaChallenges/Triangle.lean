import GeneralDeltaChallenges.Restore
import GeneralDeltaChallenges.Minors

/-! # Compressing a wing with a regular triangle augmentation

The binary witness specifies the local structure needed in the order-two
restoration step of c388fcad589b5103. Its existence is a hypothesis. In
particular the markers must read actual labels after private clearing.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Two

open Binary Replication Saturation

/-- The private section is the zero-marker fiber of a regular space.
On a cleared word the three marker values can be read at the chosen labels. -/
def Augmented {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))
    (X : Set ι) {r : ℕ} (J : Fin r → X) (a : Fin 3 → X) : Prop :=
  (∀ i j, J i ≠ a j) ∧ Function.Injective a ∧
  ∃ B : Submodule (ZMod 2) (X ⊕ Fin 3 → ZMod 2),
    Regular B ∧ Triangle B Sum.inr ∧ copies B Sum.inl = project U X ∧
    (∀ x : X → ZMod 2, Sum.elim x (0 : Fin 3 → ZMod 2) ∈ B ↔ x ∈ sectionSpace U X) ∧
    (∀ b ∈ B, (∀ i, b (.inl (J i)) = 0) → ∀ j, b (.inr j) = b (.inl (a j)))

/-- Keep only the outside and the three representatives, with exact
reconstruction of the saturated reduction by a binary expansion. -/
def Compression : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (X : Set ι) {r : ℕ}
    (J : Fin r → X) (a : Fin 3 → X),
    sectionSpace (modTwo L) X = modTwo (sectionSpace L X) →
    Function.Bijective (fun x : modTwo (sectionSpace L X) => fun i => x.val (J i)) →
    Augmented (modTwo L) X J a →
    ∃ (κ : Type) (_ : Fintype κ) (M : Submodule ℚ (κ → ℚ)),
      Minor L M ∧ Nat.card κ ≤ Nat.card ↥(Xᶜ : Set ι) + 3 ∧ Expansion (modTwo M) (modTwo L)

end GroupOptimization.GeneralDeltaIP.Two
