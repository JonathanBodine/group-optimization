import Challenges.GroupConstrainedIP.IntegerData

/-!
# Replicating a bounded equation-and-group problem

A width-zero variable keeps one copy pinned to zero. This preserves the set
of structural labels used before the replication in fact 8eb034986983d9e2(3).
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Lattice.Bits

open Matrix

variable {m : ℕ}

/-- Positions grouped by original label. -/
abbrev Index (w : Fin m → ℕ) := Σ i : Fin m, Fin (max 1 (w i))

def total (w : Fin m → ℕ) : ℕ := ∑ i, max 1 (w i)

/-- Consecutive blocks in original label order. -/
def enumerate (w : Fin m → ℕ) : Fin (total w) ≃ Index w :=
  (finSigmaFinEquiv (n := fun i ↦ max 1 (w i))).symm

/-- The map used for repeating columns, group labels and costs. -/
def label (w : Fin m → ℕ) : Fin (total w) → Fin m := Sigma.fst ∘ enumerate w

/-- Upper bound of a binary variable, including the prescribed pins. -/
def upper (w : Fin m → ℕ) (i : Fin m) : ℤ := if w i = 0 then 0 else 1

def Allowed {w : Fin m → ℕ} (ξ : Index w → ℤ) : Prop :=
  ∀ j, 0 ≤ ξ j ∧ ξ j ≤ upper w j.1

def count {w : Fin m → ℕ} (ξ : Index w → ℤ) (i : Fin m) : ℤ :=
  ∑ t, ξ ⟨i, t⟩

/-- Sum the bits in each block of a flat answer. -/
def collect (w : Fin m → ℕ) (y : Fin (total w) → ℤ) : Fin m → ℤ :=
  count (w := w) (y ∘ (enumerate w).symm)

/-- The first `x i` copies take value one. -/
def expand (w : Fin m → ℕ) (x : Fin m → ℤ) (j : Fin (total w)) : ℤ :=
  if ((enumerate w j).2.val : ℤ) < x (label w j) then 1 else 0

/-- Start with a nonnegative finite box of integer widths. -/
def Window (D : Center.Data) (w : Fin D.n → ℕ) : Prop :=
  (∀ i, D.sys.lower i = some 0) ∧ (∀ i, D.sys.upper i = some (w i : ℤ))

/-- Binary equation query with exactly the original demand, table and target.
The supplied fractions are repeated coordinatewise, without rescaling. -/
def replicate (D : Center.Data) (w : Fin D.n → ℕ) : Center.Data where
  p := D.p
  n := total w
  L := ⟨D.L.m, D.L.G, D.L.add, D.L.e, D.L.γ ∘ label w, D.L.r⟩
  sys := ⟨D.sys.T.submatrix id (label w), D.sys.b, fun _ ↦ some 0,
    fun j ↦ some (upper w (label w j))⟩
  c := ⟨D.c.num ∘ label w, D.c.den ∘ label w, fun j ↦ D.c.pos (label w j)⟩

/-- Recover a bounded integer answer by summing blocks. -/
def recover (w : Fin m → ℕ) : IP.Answer (total w) → IP.Answer m
  | .infeasible => .infeasible
  | .optimal x => .optimal (collect w x)
  | .unbounded x d => .unbounded (collect w x) (collect w d)

/-- Feasibility projects onto the original feasible set, the cost is exact
and every correct answer gives a correct original answer. -/
def ExactReplication : Prop :=
  ∀ (D : Center.Data) (w : Fin D.n → ℕ), Window D w →
    let B := replicate D w
    (∀ x, D.problem.Feasible x ↔ ∃ y, B.problem.Feasible y ∧ collect w y = x) ∧
    (∀ y, IP.evaluate B.problem.c y = IP.evaluate D.problem.c (collect w y)) ∧
    (∀ a, B.problem.Correct a → D.problem.Correct (recover w a))

end GroupOptimization.GeneralDeltaIP.Lattice.Bits
