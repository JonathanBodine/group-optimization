import GeneralDeltaChallenges.CliquePlane
import GeneralDeltaChallenges.TerminalCore

/-! # Star planes (Appendix C) -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Module Relations Block Function Terminal
open scoped Classical

/-- The retained labels have the three indicated nonzero types. -/
def Types {E : Type} (x y : Bits E) (a b c : E) : Prop :=
  x a = 1 ∧ y a = 0 ∧ x b = 0 ∧ y b = 1 ∧ x c = 1 ∧ y c = 1

/-- C.3. X is the kernel of the private part on a connected cell.
The two-dimensional reading space is the even space on the three
contacts. We allow any two-dimensional image. For any column map
m (in particular the full map including gains), membership in the
image of only P expresses equality modulo the contracted columns. -/
def StarPlane : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E),
    Clique.Component A S →
    let X := center A Sᶜ
    ∀ (f : Bits E →ₗ[ZMod 2] Bits M), finrank (ZMod 2) (X.map f) = 2 →
    ∀ x, Pair.Elementary X x → f x ≠ 0 →
    ∃ y ∈ X, let D := support x ∪ support y
             let Y := center X Dᶜ
             finrank (ZMod 2) Y = 2 ∧
             (∀ z ∈ Y, z ≠ 0 → Pair.Elementary X z ∧ (z = x ∨ z = y ∨ z = x + y)) ∧
             Y.map f = X.map f ∧ (∀ z ∈ Y, f z = 0 → z = 0) ∧
             (∃ a b c, Types x y a b c) ∧
             ∀ a b c, Types x y a b c →
               let P := D \ {a,b,c}
               (∀ z ∈ X, support z ⊆ P → z = 0) ∧
               ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] (m : Bits E →ₗ[ZMod 2] K),
                 let u := fun e ↦ m (Pi.single e 1)
                 u a + u c - m x ∈ (only P).map m ∧
                 u b + u c - m y ∈ (only P).map m ∧
                 u a + u b - (m x + m y) ∈ (only P).map m

end GroupOptimization.GeneralDeltaIP.Astra.Regular
