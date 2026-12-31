import GeneralDeltaChallenges.PathHit

/-! # Vertex profiles of a tree with labelled edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n : ℕ} {X Z : Finset (Fin r → ZMod 2)}
    {A B S : Finset (Fin r)} {x y u v : Fin r → ZMod 2}

abbrev Bits (r : ℕ) := Fin r → ZMod 2

def oneBit (i : Fin r) : Bits r := fun j ↦ if j = i then 1 else 0

def keep (S : Finset (Fin r)) (x : Bits r) : Bits r := fun i ↦ if i ∈ S then x i else 0

def supported (S : Finset (Fin r)) (x : Bits r) := ∀ i, i ∉ S → x i = 0

def link (X : Finset (Bits r)) (z : Bits r) :=
  ∃ x ∈ X, ∃ y ∈ X, y - x = z

def axes (S : Finset (Fin r)) (X : Finset (Bits r)) :=
  ∀ i ∈ S, link X (oneBit i)

structure Shape (S : Finset (Fin r)) (X : Finset (Bits r)) : Prop where
  root : (0 : Bits r) ∈ X
  bounds : ∀ x ∈ X, supported S x
  steps : axes S X
  size : X.card ≤ S.card + 1

def Size : Prop :=
  ∀ {r : ℕ} (S : Finset (Fin r)) (X : Finset (Bits r)),
    X.Nonempty → axes S X → S.card + 1 ≤ X.card

def Project : Prop :=
  ∀ {r : ℕ} {S : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X →
    ∀ B : Finset (Fin r), B ⊆ S → Shape B (X.image (keep B))

def Realization : Prop :=
  ∀ {r n : ℕ} (Y : Matrix (Fin r) (Fin n) (ZMod 2)), IsPath Y ↔
    ∃ X : Finset (Bits r), Shape univ X ∧ ∀ j, link X (Y.col j)

def SingleFiber : Prop :=
  ∀ {r : ℕ} {S : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X →
    ∀ (B : Finset (Fin r)) (i : Fin r), i ∈ S → i ∉ B →
    ∀ x ∈ X, ∀ y ∈ X, ∀ u ∈ X, ∀ v ∈ X,
      x i ≠ y i → keep B x = keep B y → u i ≠ v i → keep B u = keep B v →
      keep B x = keep B u

end GroupOptimization.GeneralDeltaIP.PathCube
