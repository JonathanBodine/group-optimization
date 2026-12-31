import GeneralDeltaChallenges.PathSlots

/-! # Testing a table of candidate realizations by Boolean implications -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

def merges {M α β : Type} (x : M → α) (y : M → β) := ∀ j l, x j = x l → y j = y l

def Preserve : Prop :=
  ∀ {M α β : Type} [Nonempty β] (x y : M → α) (p q : M → β),
    covers x y → merges x p → merges y q → covers p q

structure Candidate (r m : ℕ) where
  ok : Prop
  y : Fin m → Bits r

abbrev Table (s r m : ℕ) := Fin s → Bool → Candidate r m

variable {Y : Table s r m}

def Candidate.encode (a : Candidate r m) :=
  Value.pair (.bit (decide a.ok)) (BinaryCode.matrix (Matrix.of a.y))

def tables (Y : Table s r m) (b : Bool) := Value.vec s fun i ↦ (Y i b).encode

def sound (g : Fin m → Fin k) (T : Task s r n m) (Y : Table s r m) :=
  ∀ i a, (Y i a).ok → fits g (T i a) (Y i a).y

def found (Y : Table s r m) (b : Fin s → Bool) :=
  (∀ i, (Y i (b i)).ok) ∧ compatible univ (fun i ↦ (Y i (b i)).y)

def ban (Y : Table s r m) (i j : Stable.Node (Fin s)) :=
  ¬ (Y i.1 i.2).ok ∨ (i.1 ≠ j.1 ∧ ¬ covers (Y i.1 i.2).y (Y j.1 j.2).y)

def chosen (Y : Table s r m) := TwoChoice.pick (ban Y)

def result (Y : Table s r m) :=
  if found Y (chosen Y) then withResult (.pair (TwoChoice.bits (chosen Y))
    (positions fun i ↦ (Y i (chosen Y i)).y)) else noResult

def TableCorrect : Prop :=
  ∀ {s r m : ℕ} (Y : Table s r m), (∃ b, found Y b) ↔ found Y (chosen Y)

def CoversCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ}
    {x y : ∀ i, Fin (m i) → Bits (r i)},
    SP E (fun i ↦ BinaryCode.matrix (Matrix.of (x i))) →
    SP E (fun i ↦ BinaryCode.matrix (Matrix.of (y i))) →
    SP E (fun i ↦ .bit (decide (covers (x i) (y i))))

def TableCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {s r m : Ω → ℕ} {Y : ∀ i, Table (s i) (r i) (m i)},
    (∀ b, SP E (fun i ↦ tables (Y i) b)) → SP E (fun i ↦ result (Y i))

end GroupOptimization.GeneralDeltaIP.PathSlots
