import GeneralDeltaChallenges.PathMarks
import GeneralDeltaChallenges.PathShiftCode

/-! # Prescribed paths within parts and prescribed differences between parts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

structure Plan (n k p : ℕ) where
  inner : Finset (Fin n)
  group : Fin n → Fin k
  left : Fin k → Fin p
  right : Fin k → Fin p

variable {P : Plan n k p}

def Plan.same (P : Plan n k p) (j l : Fin n) :=
  j ∉ P.inner ∧ l ∉ P.inner ∧ P.group j = P.group l

def Part (f : Fin r → Fin p) (e : Fin p) : Finset (Fin r) := {i | f i = e}

structure Draws (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p)
    (X : Finset (Bits r)) (a c : Fin n → Bits r) (f : Fin r → Fin p) : Prop where
  shape : Shape univ X
  start : ∀ j, a j ∈ X
  finish : ∀ j, c j ∈ X
  inner : ∀ j ∈ P.inner, c j - a j = D.col j ∧ ∃ e, supported (Part f e) (D.col j)
  distinct : ∀ j ∉ P.inner, P.left (P.group j) ≠ P.right (P.group j)
  crossing : ∀ j l, P.same j l →
    supported (Part f (P.left (P.group j))) (a j - a l) ∧
    supported (Part f (P.right (P.group j))) (c j - c l) ∧
    (c j - a j) - (c l - a l) = D.col j - D.col l

def possible (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :=
  ∃ X a c f, Draws D P X a c f

def solution (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p)
    (Y : Matrix (Fin r) (Fin n) (ZMod 2)) :=
  IsPath Y ∧ (∀ j ∈ P.inner, Y.col j = D.col j) ∧
    ∀ j l, P.same j l → Y.col j - Y.col l = D.col j - D.col l

def good (F D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :=
  ∀ j l, P.group j = P.group l → (j ∈ P.inner ↔ l ∈ P.inner) ∧
    F.col j - F.col l = D.col j - D.col l

def Error : Prop :=
  ∀ {r n k p : ℕ} (F D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p),
    good F D P → ∀ Y, solution D P Y →
      (F - Y).rank ≤ k ∧ Binary.codimSum (space F) (space Y) ≤ 2*k

end GroupOptimization.GeneralDeltaIP.PathPlacement
