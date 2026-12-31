import GeneralDeltaChallenges.Readings

/-! # Reading intervals as signed unary and pair bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

open Stable.Clause (Literal)
open Stable.Box (act atLit)

variable {N m : ℕ}

def rhs (I : Box N) (z : Fin N → ℤ) (e : Literal (Fin N)) : ℤ :=
  if e.2 then I.upper e.1 - z e.1 else z e.1 - I.lower e.1

def minimum (A : Matrix (Fin N) (Fin m) ℤ) (I : Box N) (z : Fin N → ℤ)
    (k : ℤ) (v : Fin m → ℤ) : ℤ :=
  let S := univ.filter (fun e ↦ row A e = v)
  (insert k (S.image (rhs I z))).min' (insert_nonempty ..)

variable (A : Matrix (Fin N) (Fin m) ℤ) (I : Box N) (z : Fin N → ℤ)

def system : Stable.Box.System (Fin m) where
  k := N
  upper i := minimum A I z N (unit i)
  bound i j := minimum A I z (2 * (N : ℤ)) (unit i + unit j)
  box := fun _ ↦ min'_le _ _ (mem_insert_self ..)
  symm := fun _ _ ↦ by rw [add_comm]

def lift (x : Fin m → ℤ) := z + A *ᵥ x

def constants := ∀ e, row A e = 0 → 0 ≤ rhs I z e

def TransferBounds : Prop :=
  ∀ {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (I : Box N) (z : Fin N → ℤ),
    (∀ e, Simple (row A e)) → ∀ x : Fin m → ℤ,
      (I.Contains (lift A z x) ∧ ∀ i, |x i| ≤ N) ↔
      constants A I z ∧ Stable.Box.holds (system A I z) x

def TransferPacking : Prop :=
  ∀ {N m q : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (I : Box N) (z : Fin N → ℤ),
    Stable.Clause.Packing (physical A) q →
    Stable.Clause.Packing (Stable.Box.signs (system A I z)) q

end Reading

end GroupOptimization.GeneralDeltaIP.Gain
