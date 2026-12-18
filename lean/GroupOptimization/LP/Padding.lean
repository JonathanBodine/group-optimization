import GroupOptimization.LP.Status
import GroupOptimization.RAM.Interface

/-!
# Removing positive-dimension requirements of the LP solver

Prepend a zero column and a zero row. The extra variable can be discarded,
including in a ray. The Farkas and optimality multipliers on the extra
inequality are also discarded. Vertex selection is done on the original
rows in a separate lemma.
-/

namespace GroupOptimization.LP

open Polyhedra GroupSFM.Machine Matrix OAI.Optimization.LinearProgramming

variable {m n : ℕ}

def pad (x : Vec ℚ n) : Vec ℚ (n+1) := Fin.cons 0 x

def border (M : Mat ℚ m n) : Mat ℚ (m+1) (n+1) :=
  Matrix.of (Fin.cons 0 (fun i ↦ pad (M i)))

theorem pad_dot (x : Vec ℚ n) (z : Vec ℚ (n+1)) :
    pad x ⬝ᵥ z = x ⬝ᵥ Fin.tail z := by
  simp [pad, dotProduct, Fin.sum_univ_succ, Fin.tail]

theorem border_mul (M : Mat ℚ m n) (z : Vec ℚ (n+1)) :
    Fin.tail (border M *ᵥ z) = M *ᵥ Fin.tail z := by
  funext i
  change border M i.succ ⬝ᵥ z = M i ⬝ᵥ Fin.tail z
  rw [show border M i.succ = pad (M i) by ext j; simp [border], pad_dot]

theorem border_transpose (M : Mat ℚ m n) : (border M)ᵀ = border Mᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [border, pad]

@[simp] theorem tail_pad (x : Vec ℚ n) : Fin.tail (pad x) = x := by
  ext; simp [pad, Fin.tail]

theorem shrink {M : Mat ℚ m n} {b : Vec ℚ m} {x : Vec ℚ (n+1)}
    (h : border M *ᵥ x ≤ pad b) : M *ᵥ Fin.tail x ≤ b := by
  rw [← border_mul]
  intro i
  exact (h i.succ).trans_eq (congrFun (tail_pad b) i)

/-- Read the slots for the original dimensions. The multiplier and
the primal point may use overlapping source slots on different tags. -/
def extract (m n : ℕ) (s : RAM.State ℚ) : Answer m n where
  tag := s.output.getD 3
  x := Fin.tail (readVector s 0 (n+1))
  y := if s.output.getD 3 = 0 then Fin.tail (readVector s 0 (m+1))
    else Fin.tail (readVector s (n+1) (m+1))
  value := s.data ((n+1)+(m+1))
  ray := Fin.tail (readVector s (n+1) (n+1))

theorem extract_valid (M : Mat ℚ m n) (b : Vec ℚ m) (c : Vec ℚ n) (s : RAM.State ℚ)
    (h : OptimizationOutput (border M) (pad b) (pad c) s) :
    Valid M b c (extract m n s) := by
  rcases h with ⟨ht, hn, he, hl, _⟩ | ⟨ht, hx, hn, he, hc, hb, _⟩ | ⟨ht, hx, hv, hd⟩
  · left
    rw [border_transpose] at he
    rw [pad_dot] at hl
    simp only [extract, ht, Option.getD_some, ↓reduceIte]
    refine ⟨trivial, fun i ↦ hn i.succ, ?_, hl⟩
    rw [← border_mul, he]
    rfl
  · right; left
    rw [border_transpose] at he
    rw [pad_dot] at hb hc
    simp only [extract, ht, Option.getD_some, one_ne_zero, ↓reduceIte]
    refine ⟨trivial, shrink hx, fun i ↦ hn i.succ, ?_, hc, hb⟩
    rw [← border_mul, he, tail_pad]
  · right; right
    rw [pad_dot] at hd
    simp only [extract, ht, Option.getD_some]
    refine ⟨trivial, shrink hx, ?_, hd.symm ▸ zero_lt_one⟩
    rw [← border_mul]
    exact fun i ↦ hv i.succ

def call (solve : LPSolver) (M : Mat ℚ m n) (b : Vec ℚ m) (c : Vec ℚ n) : Answer m n :=
  extract m n (solve (border M) (pad b) (pad c))

theorem call_valid {solve : LPSolver} (h : LPCorrect solve) (M : Mat ℚ m n)
    (b : Vec ℚ m) (c : Vec ℚ n) : Valid M b c (call solve M b c) :=
  extract_valid M b c _ (h (Nat.succ_pos m) (Nat.succ_pos n) _ _ _)

end GroupOptimization.LP
