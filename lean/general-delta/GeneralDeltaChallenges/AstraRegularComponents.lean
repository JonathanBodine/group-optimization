import GeneralDeltaChallenges.RepairRows
import GeneralDeltaChallenges.CliqueComponents

/-! # Elementary words and coordinate components, Appendix C -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Relations Function PairRepair Clique
open scoped Classical

variable {E : Type}

/-- A union of overlap components contains each row support wholly or
not at all. Unused coordinates are unconstrained. -/
def Unsplit (B : Set E) (r : E → Bits E) (S : Set E) :=
  ∀ i ∈ B, support (r i) ⊆ S ∨ Disjoint (support (r i)) S

def OverlapPart (B : Set E) (r : E → Bits E) (S : Set E) :=
  S.Nonempty ∧ Unsplit B r S ∧ ∀ T ⊆ S, T.Nonempty → Unsplit B r T → T = S

def Induced {n : ℕ} (r : E → Bits E) (p : Fin n → E) :=
  Injective p ∧ ∀ i j, i ≠ j →
    ((support (r (p i)) ∩ support (r (p j))).Nonempty ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- C.1. The overlap components are encoded by their supports as the
minimal nonempty unions unsplit by rows. The decomposition is given
by restriction to arbitrary unions of parts, with the row span of
each part equal to the corresponding supported subspace. -/
def ElementaryWords : Prop :=
  SplitComponents ∧ Together ∧
  ∀ {E : Type} [Fintype E] (U : Space E),
    (∀ x, Pair.Elementary U x → ∃ B i, i ∈ B ∧ chart U B ∧ release U B i x) ∧
    ∀ (B : Set E) (r : E → Bits E), IdentityRows U B r →
    (∀ i ∈ B, Pair.Elementary U (r i)) ∧
    Submodule.span (ZMod 2) {x | Pair.Elementary U x} = U ∧
    (∀ S, ClosedOn U S ↔ Unsplit B r S) ∧
    (∀ S, Component U S ↔ OverlapPart B r S) ∧
    (∀ S, Unsplit B r S → Block.center U Sᶜ = rows r (B ∩ S)) ∧
    (∀ x, Pair.Elementary U x → ∃ S, OverlapPart B r S ∧ x ∈ rows r (B ∩ S)) ∧
    ∀ {n : ℕ} (p : Fin n → E), 0 < n → Set.range p ⊆ B → Induced r p →
      let w := ∑ j, r (p j)
      Pair.Elementary U w ∧ ∀ x ∈ U, x ≠ 0 → support x ⊆ support w → x = w

end GroupOptimization.GeneralDeltaIP.Astra.Regular
