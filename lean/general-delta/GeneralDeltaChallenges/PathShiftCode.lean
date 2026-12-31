import GeneralDeltaChallenges.PathShift
import GeneralDeltaChallenges.SmallSets

/-! # Enumerating deletion sets for a path chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathShift

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n s m t k : ℕ} {A F : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {S : Finset (Fin r)}
    {V W : Submodule (ZMod 2) (Fin n → ZMod 2)}

def count (r t : ℕ) := (r+1)^t

def omitted (r t : ℕ) (i : Fin (count r t)) :=
  Stable.smallSet (Stable.Numbering.fin r) t i

def input (F : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin s) (Fin n) (ZMod 2)) :=
  Value.pair (SignTable.source F) (matrix R)

def trial (A : Matrix (Fin r) (Fin n) (ZMod 2)) (T : Finset (Fin (keys A).card)) :=
  input (rows (basis A) Tᶜ) (rows (basis A) T)

def Trials : Prop :=
  ∀ (t : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
    SP E (fun i ↦ SignTable.source (A i)) →
    SP E (fun i ↦ .vec (count (keys (A i)).card t) fun j ↦
      trial (A i) (omitted _ t j))

def reply (F : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin s) (Fin n) (ZMod 2))
    (k : ℕ) (y : Value) :=
  (¬ fits F R ∧ y = noResult) ∨ ∃ z, Envelope.accepted (space F) k z ∧ y = withResult z

def ShiftAt (t k : ℕ) :=
  ∃ (q : ICode) (d e : ℕ), ∀ {r n s : ℕ}
    (F : Matrix (Fin r) (Fin n) (ZMod 2)) (R : Matrix (Fin s) (Fin n) (ZMod 2)),
    s ≤ t → Runs q d e (r+n+s) (input F R) (reply F R k)

def Reduction : Prop :=
  ∀ t k, ShiftAt t k → Envelope.SolveAt t (t+k)

def Budget : Prop :=
  (∀ b, ShiftAt (RecoverGraph.z b) (2 * RecoverGraph.groups b)) →
    RecoverGraph.Recovery

end GroupOptimization.GeneralDeltaIP.PathShift
