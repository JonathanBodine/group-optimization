import GeneralDeltaChallenges.PathPlacementCode
import GeneralDeltaChallenges.ReachCode

/-! # The partition induced by the prescribed internal paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {u v : Fin r}

def adjacency (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :
    Finset (Fin r × Fin r) :=
  {e | ∃ j ∈ P.inner, D e.1 j ≠ 0 ∧ D e.2 j ≠ 0}

def block (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (u : Fin r) :
    Finset (Fin r) :=
  {v | Stable.CanReach (adjacency D P) u v}

def blocks (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :=
  univ.image (block D P)

def linked (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :=
  ∀ j ∈ P.inner, D.col j = 0 ∨ ∃ A ∈ blocks D P, supported A (D.col j)

def Partition : Prop :=
  ∀ {r n k p : ℕ} (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p),
    (∀ i, i ∈ block D P i) ∧
    (∀ i j, j ∈ block D P i ↔ block D P i = block D P j) ∧
    (∀ A ∈ blocks D P, A.Nonempty) ∧
    (∀ A ∈ blocks D P, ∀ B ∈ blocks D P, A ≠ B → Disjoint A B) ∧
    (blocks D P).biUnion id = univ ∧ linked D P

def BlockCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {P : ∀ i, Plan (n i) (k i) (p i)},
    SP E (fun i ↦ input (D i) (P i)) →
    SP E (fun i ↦ .vec (r i) fun j ↦ .mask (block (D i) (P i) j))

def Contained : Prop :=
  ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
    {X : Finset (Bits r)} {a c : Fin n → Bits r} {f : Fin r → Fin p},
    Draws D P X a c f → ∀ A ∈ blocks D P, ∃ e, A ⊆ Part f e

def Face : Prop :=
  ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
    {X : Finset (Bits r)} {a c : Fin n → Bits r} {f : Fin r → Fin p},
    Draws D P X a c f → ∀ A ∈ blocks D P, ∀ B : Finset (Fin r), Disjoint A B →
    ∃ z, atFace X A B z

def BlockCover : Prop :=
  ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
    {X : Finset (Bits r)} {a c : Fin n → Bits r} {f : Fin r → Fin p},
    Draws D P X a c f → ∀ A ∈ blocks D P, ∀ B ∈ blocks D P, A ≠ B →
    ∃ u v, ∀ x ∈ X, keep A x = u ∨ keep B x = v

end GroupOptimization.GeneralDeltaIP.PathPlacement
