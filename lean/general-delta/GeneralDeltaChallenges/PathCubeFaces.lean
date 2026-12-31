import GeneralDeltaChallenges.PathCube

/-! # Projected positions of disjoint blocks of tree edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n : ℕ} {X Z : Finset (Fin r → ZMod 2)}
    {A B S : Finset (Fin r)} {x y u v : Fin r → ZMod 2}

def atFace (X : Finset (Bits r)) (A B : Finset (Fin r)) (p : Bits r) :=
  ∀ i ∈ A, ∃ x ∈ X, ∃ y ∈ X, y - x = oneBit i ∧ keep B x = p

def Cover : Prop :=
  ∀ {r : ℕ} {S A B : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X →
    A ⊆ S → B ⊆ S → A.Nonempty → B.Nonempty → Disjoint A B → ∀ p q,
    atFace X A B p → atFace X B A q →
    ∀ x ∈ X, keep A x = q ∨ keep B x = p

def UniquePair : Prop :=
  ∀ {r : ℕ} {S : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X →
    ∀ x ∈ X, ∀ y ∈ X, ∀ u ∈ X, ∀ v ∈ X, y - x = v - u → x ≠ y →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def projects (X : Finset (Bits r)) (A : Finset (Fin r)) := X.image (keep A)

def attach (X Z : Finset (Bits r)) (u : Bits r) :=
  X ∪ Z.image (fun v ↦ v + u)

def Attach : Prop :=
  ∀ {r : ℕ} {A B : Finset (Fin r)} {X Z : Finset (Bits r)},
    Shape A X → Shape B Z → Disjoint A B → ∀ u ∈ X,
      Shape (A ∪ B) (attach X Z u) ∧
      (∀ z, link X z ∨ link Z z → link (attach X Z u) z)

end GroupOptimization.GeneralDeltaIP.PathCube
