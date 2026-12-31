import GeneralDeltaChallenges.ReadingProgram
import GeneralDeltaChallenges.Replication

/-! # Subdivision of a signed reading -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading.Path

variable {N n m : ℕ} (π : Fin N → Fin n)

def first (e : Fin N) := ∀ f, π f = π e → e ≤ f

def last (e : Fin N) := ∀ f, π f = π e → f ≤ e

def next (e f : Fin N) :=
  π e = π f ∧ e < f ∧ ∀ g, π g = π e → e < g → f ≤ g

def bridges := univ.filter fun e ↦ ¬ last π e

def slot (i : Fin (bridges π).card) := (bridges π).orderEmbOfFin rfl i

/-- Put the first nonzero entry at one end, and the rest at the other. -/
def front (v : Fin m → ℤ) (j : Fin m) :=
  if ∀ i, v i ≠ 0 → j ≤ i then v j else 0

def base (A : Matrix (Fin n) (Fin m) ℤ) (e : Fin N) (j : Fin m) :=
  (if first π e then front (A (π e)) j else 0) +
    (if last π e then A (π e) j - front (A (π e)) j else 0)

def link (e : Fin N) (i : Fin (bridges π).card) : ℤ :=
  if e = slot π i then 1 else if next π (slot π i) e then -1 else 0

def expand (A : Matrix (Fin n) (Fin m) ℤ) :
    Matrix (Fin N) (Fin (m + (bridges π).card)) ℤ :=
  Matrix.of fun e ↦ Fin.append (base π A e) (link π e)

def Shape : Prop :=
  ∀ {N n m : ℕ} (π : Fin N → Fin n) (A : Matrix (Fin n) (Fin m) ℤ),
    (∀ e, Simple (A e)) → ∀ i, Simple (expand π A i)

def Ground : Prop :=
  ∀ {N n m : ℕ} (π : Fin N → Fin n) (A : Matrix (Fin n) (Fin m) ℤ),
    Function.Surjective π → (∀ e, Simple (A e)) → grounded A → grounded (expand π A)

def Space : Prop :=
  ∀ {N n m : ℕ} (π : Fin N → Fin n) (A : Matrix (Fin n) (Fin m) ℤ),
    Function.Surjective π → space (expand π A) = Replication.copies (space A) π

def labels := Value.vec N fun e ↦ .idx (π e).val

end Reading.Path

end GroupOptimization.GeneralDeltaIP.Gain
