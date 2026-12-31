import GeneralDeltaChallenges.SignRows
import GeneralDeltaIP.SignMasked.Results

/-! # Extending a partial signing by matching the signs of its earlier rows -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Matrix
open scoped Classical

variable {r n : ℕ} {B C : Matrix (Fin r) (Fin n) ℤ}

private theorem row_signs (tu : C.IsTotallyUnimodular) (i : Fin r) :
    Signs (BinaryCode.nz ((C.map (Int.castRingHom (ZMod 2))) i)) (C i) := by
  intro j
  obtain ⟨s, hs⟩ := tu.apply i j
  have val : C i j = 0 ∨ C i j = 1 ∨ C i j = -1 := by
    rw [← hs]
    cases s <;> decide
  simp only [BinaryCode.nz, Matrix.map_apply]
  rcases val with h | h | h <;> simp [h]

private theorem same_zeros {S : Finset (Fin n)} {x : Fin n → ℤ}
    (h : Signs S x) (j : Fin n) : x j = 0 ↔ j ∉ S := by
  have entry := h j
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj] at entry
    exact ⟨fun hz ↦ by simp [hz] at entry, fun hn ↦ (hn hj).elim⟩
  rw [ite_eq_right hj] at entry
  exact ⟨fun _ ↦ hj, fun _ ↦ entry⟩

private def earlier (C : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) :=
  Matrix.of fun k j ↦ if k.val < i.val then C k j else 0

private theorem stack_earlier (tu : C.IsTotallyUnimodular) (i : Fin r) :
    (stack (earlier C i) (C i)).IsTotallyUnimodular := by
  let f : Fin (r+1) → Fin r := Fin.cons i id
  have eq : stack (earlier C i) (C i) =
      Matrix.of fun k j ↦ if k.val ≤ i.val then (C.submatrix f id) k j else 0 := by
    ext k j
    cases k using Fin.cases with
    | zero =>
      rw [Matrix.of_apply, Fin.val_zero, ite_eq_left (Nat.zero_le i.val)]
      rfl
    | succ k =>
      change (if k.val < i.val then C k j else 0) =
        (if k.val + 1 ≤ i.val then C k j else 0)
      rfl
  rw [eq]
  exact maskRows (tu.submatrix f id) (fun k ↦ k.val ≤ i.val)

theorem canExtend : CanExtend := by
  rintro r n A B i ⟨C, tu, rfl⟩ fit good
  have pattern (k j) : earlier C i k j = 0 ↔ B k j = 0 := by
    rw [same_zeros (fit k) j]
    by_cases lt : k.val < i.val
    · simpa only [earlier, Matrix.of_apply, ite_eq_left lt] using same_zeros (row_signs tu k) j
    rw [earlier, Matrix.of_apply, ite_eq_right lt, ite_eq_right lt]
    simp
  have old : (earlier C i).IsTotallyUnimodular :=
    maskRows tu (fun k ↦ k.val < i.val)
  obtain ⟨s,t,sign⟩ := Polyhedra.uniqueSigning _ _ _ _ old good pattern
  let x := fun j ↦ C i j * (t j : ℤ)
  refine ⟨x, ?_, ?_⟩
  · intro j
    rcases Int.isUnit_iff.mp (t j).isUnit with eq | eq <;>
      simpa [x, eq] using row_signs tu i j
  let u : Fin (r+1) → ℤˣ := Fin.cons 1 s
  have eq : stack B x = Matrix.of fun k j ↦
      (u k : ℤ) * stack (earlier C i) (C i) k j * t j := by
    ext k j
    cases k using Fin.cases with
    | zero => exact (congrArg (fun a : ℤ ↦ a * t j) (one_mul (C i j))).symm
    | succ k => exact sign k j
  rw [eq]
  exact Polyhedra.tu_signs (stack_earlier tu i) u t

end GroupOptimization.GeneralDeltaIP.SignTable
