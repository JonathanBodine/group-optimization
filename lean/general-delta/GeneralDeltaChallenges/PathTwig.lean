import GeneralDeltaChallenges.PathPositions
import GeneralDeltaChallenges.PathCubeFaces

/-! # Forcing a common endpoint with a single extra tree edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n : ℕ} {X Z : Finset (Fin r → ZMod 2)}
    {A B S : Finset (Fin r)} {x y u v : Fin r → ZMod 2}

def Common : Prop :=
  ∀ {r : ℕ} {S B : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X → B ⊆ S →
    ∀ i ∈ S, i ∉ B → ∀ u ∈ X, ∀ v ∈ X, v - u = oneBit i →
    ∀ z : Bits r, supported B z → link X z → link X (z + oneBit i) →
      keep B u + z ∈ projects X B

def grow (x : Bits r) (d : ℕ) : Bits (r+d) := Fin.append x 0

def cut {d : ℕ} (x : Bits (r+d)) : Bits r := fun i ↦ x (i.castAdd d)

def old (r d : ℕ) : Finset (Fin (r+d)) := univ.image (Fin.castAdd d : Fin r → _)

def Trim : Prop :=
  ∀ {r d : ℕ} {Z : Finset (Bits (r+d))}, Shape univ Z →
    Shape univ (Z.image (cut (r := r) (d := d)))

def Grow : Prop :=
  ∀ {r d : ℕ} {X : Finset (Bits r)}, Shape univ X → ∀ v : Fin d → Bits r, (∀ i, v i ∈ X) →
    ∃ Z : Finset (Bits (r+d)), Shape univ Z ∧
      (∀ x ∈ X, grow x d ∈ Z) ∧
      (∀ i, grow (v i) d + oneBit (i.natAdd r) ∈ Z)

def ExtendAxes : Prop :=
  ∀ {r : ℕ} {S : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X →
    ∃ Z, Shape univ Z ∧ X ⊆ Z

end GroupOptimization.GeneralDeltaIP.PathCube
