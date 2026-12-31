import GeneralDeltaChallenges.PathBlocks
import GeneralDeltaChallenges.PathSlots

/-! # One trial for each possible endpoint part of a block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)}
    {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r}

def start (j : Fin n) : Fin (1+(n+n)) := (j.castAdd n).natAdd 1
def finish (j : Fin n) : Fin (1+(n+n)) := (j.natAdd n).natAdd 1

def marks {α : Type} (o : α) (a c : Fin n → α) :=
  Fin.append (fun _ : Fin 1 ↦ o) (Fin.append a c)

def groups (P : Plan n k p) : Fin (1+(n+n)) → Fin (1+(k+k)) :=
  marks 0 (fun j ↦ if j ∈ P.inner then 0 else start (P.group j))
    (fun j ↦ if j ∈ P.inner then 0 else finish (P.group j))

def cell (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (i : Fin r) :=
  if ∀ j ∈ block D P i, i ≤ j then block D P i else ∅

def inside (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (A : Finset (Fin r)) :=
  (Matrix.of (fun j ↦ if j ∈ P.inner then keep A (D.col j) else 0))ᵀ

def changing (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (A : Finset (Fin r)) :=
  (univ.filter fun j ↦ ∃ l, P.same j l ∧ keep A (D.col j) ≠ keep A (D.col l))

def endpoint (P : Plan n k p) (b : Bool) := if b then P.right else P.left

def sends (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (A : Finset (Fin r))
    (b s : Bool) (j : Fin n) :=
  j ∉ P.inner ∧ ∃ h : (changing D P A).Nonempty,
    endpoint P s (P.group j) = endpoint P b (P.group ((changing D P A).min' h))

def shifts (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (A : Finset (Fin r))
    (b : Bool) :=
  marks (0 : Bits r) (fun j ↦ if sends D P A b false j then keep A (D.col j) else 0)
    (fun j ↦ if sends D P A b true j then keep A (D.col j) else 0)

def segment (x : Fin (1+(n+n)) → Bits r) (j : Fin n) := x (finish j) - x (start j)

def check (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) (A : Finset (Fin r))
    (z : Fin (1+(n+n)) → Bits r) :=
  ∀ j l, P.same j l → segment z j - segment z l = keep A (D.col j - D.col l)

def tests (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p) :
    PathSlots.Task r r n (1+(n+n)) :=
  fun i b ↦ let A := cell D P i
            let z := shifts D P A b
            ⟨check D P A z,inside D P A,z⟩

def hidden (P : Plan n k p) (a c : Fin n → Bits r) :=
  marks (0 : Bits r) (fun j ↦ if j ∈ P.inner then 0 else a j)
    (fun j ↦ if j ∈ P.inner then 0 else c j)

def paint (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p)
    (x : Fin r → Fin (1+(n+n)) → Bits r) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  (Matrix.of (fun j ↦ if j ∈ P.inner then D.col j else
    ∑ i, keep (cell D P i) (segment (x i) j)))ᵀ

def Cells : Prop :=
  ∀ {r n k p : ℕ} (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p),
    (∀ i, cell D P i = ∅ ∨ cell D P i ∈ blocks D P) ∧
    (∀ i j, i ≠ j → Disjoint (cell D P i) (cell D P j)) ∧
    univ.biUnion (cell D P) = univ ∧
    (∀ A ∈ blocks D P, ∃ i, cell D P i = A) ∧
    ∀ z : Bits r, ∑ i, keep (cell D P i) z = z

def Options : Prop :=
  ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
    {X : Finset (Bits r)} {a c : Fin n → Bits r} {f : Fin r → Fin p},
    Draws D P X a c f → ∀ A : Finset (Fin r), (A = ∅ ∨ A ∈ blocks D P) →
      ∃ b, check D P A (shifts D P A b) ∧
        PathSlots.agrees (groups P) (shifts D P A b) (keep A ∘ hidden P a c)

def Supply : Prop :=
  ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p},
    possible D P → PathSlots.possible (groups P) (tests D P)

def Assemble : Prop :=
  ∀ {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}
    {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r},
    PathSlots.accepts (groups P) (tests D P) b x → solution D P (paint D P x)

end GroupOptimization.GeneralDeltaIP.PathPlacement
