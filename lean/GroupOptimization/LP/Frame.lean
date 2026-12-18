import GroupOptimization.Circuits.Bound
import GroupOptimization.LP.Digits
import GroupOptimization.LP.Determinant

/-!
# Bounding the change of every reading on a lifted circuit

For a maximizing LP with upper bounds Ax ≤ b, append first the objective
and then the original variables. The result has full column rank for
every input. A coarse determinant estimate depends only on the explicit
matrix and integral objective, never on a denominator of the LP solution.
-/

namespace GroupOptimization.LP

open GroupOptimization.Circuits Matrix Finset

variable {m n : ℕ}

abbrev Slot (m n : ℕ) := Option (Fin m) ⊕ Fin n

abbrev mainSlot : Slot m n := .inl none
abbrev rowSlot (i : Fin m) : Slot m n := .inl (some i)

def frame (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    Matrix (Slot m n) (Fin n) ℤ :=
  Matrix.of fun i ↦ match i with
    | .inl none => c
    | .inl (some j) => A j
    | .inr j => (1 : Matrix (Fin n) (Fin n) ℤ) j

variable (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ)

theorem full : Full (frame A c) := by
  refine full_iff.mpr ⟨Sum.inr, ?_⟩
  change (1 : Matrix (Fin n) (Fin n) ℤ).det ≠ 0
  simp

/-- Uniform input height by summation, with no maximum operation. -/
def mass : ℕ := 1 + ∑ j, ((c j).natAbs + ∑ i, (A i j).natAbs)

theorem frame_le (i : Slot m n) (j : Fin n) :
    ((frame A c) i j).natAbs ≤ mass A c := by
  have hj : (c j).natAbs + ∑ i, (A i j).natAbs ≤ mass A c :=
    (single_le_sum (f := fun k ↦ (c k).natAbs + ∑ i, (A i k).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans (Nat.le_add_left _ _)
  rcases i with (_ | i) | i
  · exact (Nat.le_add_right _ _).trans hj
  · exact (single_le_sum (f := fun k ↦ (A k j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans ((Nat.le_add_left _ _).trans hj)
  · change ((1 : Matrix (Fin n) (Fin n) ℤ) i j).natAbs ≤ _
    rw [Matrix.one_apply]
    split <;> simp [mass]

/-- A simple power is convenient to evaluate by a bounded loop. -/
def cap : ℕ := ((n + 1) * mass A c) ^ n

def radix : ℕ := m * cap A c + 1

theorem minor_le (f : Fin n → Slot m n) : magn (frame A c) f ≤ cap A c := by
  exact det_power_bound ((frame A c).submatrix f id) fun i j ↦ frame_le A c (f i) j

theorem direction_le {g : Slot m n → ℤ} (hg : Circuit (columns (frame A c)) g)
    (i : Slot m n) : (g i).natAbs ≤ cap A c := by
  apply (circuit_of_frame (full A c) hg i).trans
  exact (Nat.div_le_self _ _).trans (Finset.sup_le_iff.mpr (fun f _ ↦ minor_le A c f))

/-- Readings of the displacement, including its primary price. -/
def lift : (Fin n → ℝ) →ₗ[ℝ] (Slot m n → ℝ) := (realMat (frame A c)).mulVecLin

theorem lift_main (x : Fin n → ℝ) :
    lift A c x mainSlot = realVec c ⬝ᵥ x := rfl

theorem lift_row (x : Fin n → ℝ) (i : Fin m) :
    lift A c x (rowSlot i) = (realMat A *ᵥ x) i := rfl

end GroupOptimization.LP
