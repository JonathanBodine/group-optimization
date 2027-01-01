import GeneralDeltaChallenges.RelationOpening
import GeneralDeltaChallenges.CliqueComponents
import GeneralDeltaChallenges.BlockGood

/-! # Parceled sections and the move of a type -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Parcels

open Binary Relations Block Clique Function Module
open scoped Classical

/-- B.3. Active outputs are identified first, with the proposed union of
parcels still given separately. Output parts are indexed by P. Directness
uses disjoint supports and independent restrictions to arbitrary subfamilies. -/
def Structure : Prop :=
  (∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (L : Relations.Rel E M) (g : M → I) (C : Space I) (A : Set M),
    (∀ i, ∃ a ∈ A, g a = i) → (∀ i, ∃ c ∈ C, c i ≠ 0) →
    (∀ z, (∃ x ∈ L, marks E M x = z) ↔ support z ⊆ A ∧ collapse g z ∈ C) →
    active L = A) ∧
  SplitComponents ∧
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Relations.Rel E M) (s r : ℕ) (g : M → I) (C : Space I),
    EvenMarks T → Maximum T s r → Grouped T L s r g C → MaxGroup T L s r →
    let D := active L
    let h := g ∘ (Subtype.val : D → M)
    let R := L.map (LinearMap.funLeft (ZMod 2) (ZMod 2) (Sum.map id (Subtype.val : D → M)))
    (∀ d, Pure L g d ∨ ∃ i F, Literal R h d i F) ∧
    (∀ d e i F G, Literal R h d i F → Literal R h e i G → F ⊆ G ∨ G ⊆ F ∨ Disjoint F G) ∧
    let U := Block.keep T (live L)ᶜ
    let O := Set.range (Sum.inr : M → E ⊕ M)
    (∀ x, Pair.Elementary U x → wt (marks E M x) = 0 ∨ (wt (marks E M x) = 2 ∧ x ∈ T)) ∧
    ∀ tag : E ⊕ M → E ⊕ M, Clique.Independent U tag → (∀ i, Component U (tag ⁻¹' {tag i})) →
      let P := tag '' (live U ∩ O)
      let H := tag ⁻¹' P
      H ⊆ (live L)ᶜ ∧ center U Hᶜ ≤ T ∧ T = center T H ⊔ center U Hᶜ ∧
      active (center T H) = D ∧ ∀ S ⊆ P, ClosedOn T (tag ⁻¹' S)

/-- B.D. A projected elementary word represented by any lift y, with
its coset specified by the representative codeMap E g y. -/
def Move : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Relations.Rel E M) (s r : ℕ) (g : M → I) (C : Space I)
    (y : Bits (E ⊕ M)) (d : E) (i : I) (F : Set M),
    EvenMarks T → Maximum T s r → Grouped T L s r g C → active L = Set.univ →
    y ∈ T → Pair.Elementary (Block.keep T (live L)ᶜ) ((live L)ᶜ.indicator y) →
    Literal L g d i F → residual d F y = 1 →
    let V := pivot L y d
    ∃ j, codeMap E g y - pair i j ∈ C ∧ Grouped T V s r (transfer g F j) C ∧
      active V = Set.univ ∧ V = center T (insert (Sum.inl d) (live L ∪ support y)ᶜ) ∧
      (∀ e ∈ rest L, ∀ x ∈ V, x (.inl e) = parity F (marks E M x) * y (.inl e)) ∧
      (∀ e G, Typed L g e G → G ≠ fiber g i \ F →
        Typed V (transfer g F j) e (changeSet G F (residual e G y))) ∧
      ∀ e ∈ pureSet V (transfer g F j), e ∈ pureSet L g ∨ Literal L g e i (fiber g i \ F)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Parcels
