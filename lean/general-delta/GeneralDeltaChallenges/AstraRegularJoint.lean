import GeneralDeltaChallenges.WingRebuild
import GeneralDeltaChallenges.Relations

/-! # Joint readings on retained parts and untouched blocks -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Joint

open Binary Function Wing Block Relations
open scoped Classical

variable {ι C A M : Type}

abbrev Form (ι : Type) := Bits ι →ₗ[ZMod 2] ZMod 2

/-- Nonzero quotient readings on untouched blocks, extended to all local inputs. -/
structure Untouched (U : Space ι) (D : Set ι) (g : Form ι) : Prop where
  locality : ∀ x y : Bits ι, (∀ i ∈ D, x i = y i) → g x = g y
  kills : ∀ x ∈ U, support x ⊆ D → g x = 0
  nonzero : ∃ x ∈ U, g x ≠ 0

/-- B.L. Y is deleted and Z pinned, retaining zero placeholders.
Arbitrary repetitions and omissions of untouched readings are allowed. -/
def Readings : Prop :=
  ∀ {ι C A M : Type} [Fintype ι] [Fintype C] [Fintype A] [Fintype M]
    (B : Space ι) (p : ι → C) (I Y Z : Set ι) (D : A → Set ι) (c : M → C)
    (f : A → Form ι) (g : M → Form ι),
    Pivots B p I → Whole p Y → Whole p Z → Disjoint Y Z →
    Pairwise (fun i j ↦ Disjoint (D i) (D j)) →
    (∀ a, Whole p (D a) ∧ Disjoint (D a) (Y ∪ Z)) →
    let W := chop B Y Z
    (∀ a, cutOrder W (D a) = 1 ∧ Bit W (D a) (f a)) →
    (∀ m, let S := fiber p (c m)
          Disjoint S (Y ∪ Z) ∧ (∀ a, Disjoint S (D a)) ∧
          Shows (center B I) S Set.univ ∧ Untouched B S (g m)) →
    regularDistance (W.map (LinearMap.pi (Sum.elim f g))) ≤ regularDistance (center B I)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Joint
