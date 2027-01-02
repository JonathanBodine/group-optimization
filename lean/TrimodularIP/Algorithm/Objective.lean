import TrimodularIP.Algorithm.Threshold

/-!
# The objective interval of Theorem 3.6

Cramer's rule on a full row basis uses at most one column of right-hand
sides. We keep the factorial in Mathlib's determinant bound, as in the
paper. Compare the power estimate in Paper II's LP/Determinant.lean.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {x : Fin n → ℤ}

structure Admissible (X : UnitBox ι n) : Prop where
  full : Full X.Q
  minors : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3

def entrySize (X : UnitBox ι n) : ℕ :=
  max 1 (max (univ.sup fun i ↦ univ.sup fun j ↦ (X.Q i j).natAbs)
    (1 + univ.sup fun i ↦ (X.a i).natAbs))

def objectiveBound (X : UnitBox ι n) (ℓ : Fin n → ℤ) : ℕ :=
  n.factorial * X.entrySize ^ n * ∑ i, (ℓ i).natAbs

theorem entry_le (X : UnitBox ι n) (i : ι) (j : Fin n) :
    |X.Q i j| ≤ (X.entrySize : ℤ) := by
  rw [← Int.natCast_natAbs,Int.ofNat_le]
  unfold entrySize
  exact le_max_of_le_right (le_max_of_le_left
    ((le_sup (f := fun j ↦ (X.Q i j).natAbs) (mem_univ j)).trans
      (le_sup (f := fun k ↦ univ.sup fun j ↦ (X.Q k j).natAbs) (mem_univ i))))

theorem image_le {u} (hu : X.Feasible u) (i : ι) :
    |(realMat X.Q *ᵥ u) i| ≤ (X.entrySize : ℝ) := by
  have hb : 1 + (X.a i).natAbs ≤ X.entrySize :=
    le_max_of_le_right (le_max_of_le_right (Nat.add_le_add_left
      (le_sup (f := fun j ↦ (X.a j).natAbs) (mem_univ i)) 1))
  have he : 1 + |(X.a i : ℝ)| ≤ (X.entrySize : ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hb
  have hs := hu.1 i
  unfold slack at hs
  rw [abs_le]
  constructor <;> linarith [le_abs_self (X.a i : ℝ),neg_le_abs (X.a i : ℝ)]

theorem coordinate_bound (hf : Full X.Q) {u} (hu : X.Feasible u) (j : Fin n) :
    |u j| ≤ (n.factorial : ℝ) * (X.entrySize : ℝ)^n := by
  obtain ⟨f,hd⟩ := full_iff.mp hf
  let A := X.Q.submatrix f id
  let M := realMat A
  have hdn : 1 ≤ |M.det| := by
    have hs : 1 ≤ |A.det| := Int.add_one_le_of_lt (abs_pos.mpr hd)
    unfold M
    rw [realMat_det]
    exact_mod_cast hs
  have hh (i k) : |M.updateCol j (M *ᵥ u) i k| ≤ (X.entrySize : ℝ) := by
    rw [updateCol_apply]
    split
    · exact image_le hu (f i)
    · change |(X.Q (f i) k : ℝ)| ≤ _
      exact_mod_cast X.entry_le (f i) k
  have he := Matrix.det_le (abv := AbsoluteValue.abs) hh
  change |(M.updateCol j (M *ᵥ u)).det| ≤
    (Fintype.card (Fin n)).factorial • (X.entrySize : ℝ)^Fintype.card (Fin n) at he
  rw [Fintype.card_fin,nsmul_eq_mul,← cramer_apply,cramer_eq_adjugate_mulVec,
    mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,
    smul_eq_mul,abs_mul] at he
  exact (le_mul_of_one_le_left (abs_nonneg _) hdn).trans he

theorem objective_bound (hf : Full X.Q) {u} (hu : X.Feasible u) (ℓ : Fin n → ℤ) :
    |realVec ℓ ⬝ᵥ u| ≤ (X.objectiveBound ℓ : ℝ) := by
  simp only [objectiveBound,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,
    dotProduct,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul,mul_comm]
  have he : |realVec ℓ j| = ((ℓ j).natAbs : ℝ) := by
    change |(ℓ j:ℝ)| = _
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [← he]
  exact mul_le_mul_of_nonneg_right (coordinate_bound hf hu j) (abs_nonneg _)

theorem objective_bound_int (hf : Full X.Q) (hu : X.Feasible (realVec x))
    (ℓ : Fin n → ℤ) : |ℓ ⬝ᵥ x| ≤ (X.objectiveBound ℓ : ℤ) := by
  have h := objective_bound hf hu ℓ
  rw [← cast_dot_chart] at h
  exact_mod_cast h

end GroupOptimization.TrimodularIP.UnitBox
