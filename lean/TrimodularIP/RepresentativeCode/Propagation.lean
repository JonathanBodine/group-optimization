import TrimodularIP.RepresentativeCode.Signs

/-! # Parallel sign propagation for Lemma 4.6

Column j starts a search at vertex j with sign +1. If a vertex i has
not received a sign from j, every incident equation supplies the sign
transmitted by its other endpoint, or zero for an unreached endpoint.
The diagonal terms in the matrix product vanish at an unreached vertex.
All nonzero messages agree in a consistent system. Keep the first
sign received, and read the greatest reached source at the end.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode.Propagation

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {M : Mat ℤ m n}

def clip (x : ℤ) : ℤ := if x = 0 then 0 else if x < 0 then -1 else 1

def step (M : Mat ℤ m n) (B : Mat ℤ n n) : Mat ℤ n n :=
  of fun i j ↦ if B i j = 0 then clip (-(Mᵀ * (M * B)) i j) else B i j

def table (M : Mat ℤ m n) : ℕ → Mat ℤ n n
  | 0 => 1
  | k+1 => step M (table M k)

theorem keep {k : ℕ} {i j : Fin n} (h : table M k i j ≠ 0) :
    table M (k+1) i j = table M k i j := by
  simp [table,step,h]

theorem diagonal (M : Mat ℤ m n) (k : ℕ) (j : Fin n) :
    table M k j j = 1 := by
  induction k with
  | zero => simp [table]
  | succ k ih => exact (keep (by rw [ih];decide)).trans ih

theorem bounded (M : Mat ℤ m n) (k : ℕ) (i j : Fin n) :
    |table M k i j| ≤ 1 := by
  induction k with
  | zero => simp [table,Matrix.one_apply];split <;> simp
  | succ k ih =>
    by_cases h : table M k i j = 0
    · simp [table,step,h,clip];split_ifs <;> simp
    rw [keep h];exact ih

theorem found (M : Mat ℤ m n) (i : Fin n) : ∃ j, table M n i j ≠ 0 :=
  ⟨i,by rw [diagonal];decide⟩

def origin (M : Mat ℤ m n) (i : Fin n) := Machine.pick (found M i)

def solution (M : Mat ℤ m n) (i : Fin n) := table M n i (origin M i)

end GroupOptimization.TrimodularIP.RepresentativeCode.Propagation
