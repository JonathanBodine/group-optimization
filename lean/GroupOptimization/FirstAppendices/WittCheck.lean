module

public import Mathlib.Data.ZMod.Basic

/-!
# A small certificate for the punctured Witt design

Three starter lists and their affine images under translations and
multiplication by nonzero squares modulo 23 suffice. The kernel
checks 3 × 3 × 11 × 23 normalized intersections, excluding only the
diagonal identity. All auxiliary computations are on natural numbers.
-/

@[expose] public section

namespace GroupOptimization.Witt

def seed : Fin 3 → List ℕ
  | 0 => [0,1,2,3,9,12,21]
  | 1 => [0,1,2,3,4,15,17,20]
  | _ => [0,1,2,3,5,6,8,13]

def scales : List ℕ := [1,2,3,4,6,8,9,12,13,16,18]

def overlap (i j : Fin 3) (a b : ℕ) : ℕ :=
  ((seed j).filter fun x ↦ (seed i).contains ((a*x+b)%23)).length

private def passes (i j : Fin 3) : Bool :=
  scales.all fun a ↦ (List.range 23).all fun b ↦
    (i == j && a == 1 && b == 0) || overlap i j a b ≤ 4

set_option maxHeartbeats 800000 in
private theorem checks (i j : Fin 3) : passes i j = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem certified {i j : Fin 3} {a b : ℕ} (ha : a ∈ scales) (hb : b < 23)
    (hn : ¬ (i = j ∧ a = 1 ∧ b = 0)) : overlap i j a b ≤ 4 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (checks i j) a ha) b (List.mem_range.mpr hb)
  simpa [and_assoc,hn] using h

end GroupOptimization.Witt
