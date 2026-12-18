import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowRhs

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.RowBound

open Polyhedra Matrix Finset MinorBounds OrderedRow IP GroupSFM GroupSFM.Machine
open Circuits (columns realMat μ)
open scoped Classical
variable {p n k r D : ℕ} {T : Mat ℤ p n} {w v : Fin k → OrderedRow n} {U : Submodule ℝ (Vec ℝ n)}

def integral (b : Vec ℤ p) (h : Retained T w D) : Prop :=
  ∀ i, denom h i ∣ numer b h i

instance (b : Vec ℤ p) (h : Retained T w D) : Decidable (integral b h) := by
  unfold integral
  infer_instance

theorem required {b : Vec ℤ p} (h : Retained T w D) {x : Vec ℤ n}
    (hx : PrefixSolution T b w k (intVec ℚ x)) : integral b h := by
  intro i
  have hh : PrefixSolution T b w i.val (intVec ℚ x) :=
    ⟨hx.1,fun j hj ↦ hx.2 j (Nat.lt_trans hj i.isLt)⟩
  have ht := (scaled_eq h i hh).mpr (hx.2 i i.isLt)
  refine ⟨short h i ⬝ᵥ x,?_⟩
  have he : ((short h i ⬝ᵥ x : ℤ) : ℚ) = intVec ℚ (short h i) ⬝ᵥ intVec ℚ x :=
    (Int.castRingHom ℚ).map_dotProduct _ _
  rw [← he] at ht
  exact_mod_cast ht.symm

theorem advance {b : Vec ℤ p} (h : Retained T w D) (hi : integral b h) (i : Fin k)
    {x : Vec ℚ n} (hx : PrefixSolution T b w i.val x) :
    ((w i).den : ℚ) * (intVec ℚ (w i).w ⬝ᵥ x) = (w i).num ↔
    ((result b h i).den : ℚ) * (intVec ℚ (result b h i).w ⬝ᵥ x) = (result b h i).num := by
  rw [← scaled_eq h i hx]
  have he : (numer b h i : ℚ) = (denom h i : ℚ) * ((numer b h i / denom h i : ℤ) : ℚ) := by
    exact_mod_cast (Int.mul_ediv_cancel' (hi i)).symm
  rw [he, mul_right_inj' (Int.cast_ne_zero.mpr (denom_ne h i))]
  simp only [result,Nat.cast_one,one_mul]

theorem preserves {b : Vec ℤ p} (h : Retained T w D) (hi : integral b h) :
    ∀ j, j ≤ k → ∀ x, PrefixSolution T b w j x ↔ PrefixSolution T b (result b h) j x := by
  intro j hj x
  induction j with
  | zero => simp [PrefixSolution]
  | succ j ih =>
    have prev := ih (Nat.le_of_succ_le hj)
    have bind (v : Fin k → OrderedRow n) :
        PrefixSolution T b v (j+1) x ↔ PrefixSolution T b v j x ∧
        ((v ⟨j,hj⟩).den : ℚ) * (intVec ℚ (v ⟨j,hj⟩).w ⬝ᵥ x) = (v ⟨j,hj⟩).num := by
      constructor
      · rintro ⟨ht,hw⟩
        exact ⟨⟨ht,fun i hi ↦ hw i (Nat.lt_succ_of_lt hi)⟩,hw _ (Nat.lt_succ_self j)⟩
      rintro ⟨⟨ht,hw⟩,hh⟩
      refine ⟨ht,fun i hi ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|hl
      · exact hw i hl
      rw [show i = ⟨j,hj⟩ from Fin.ext hl]
      exact hh
    rw [bind,bind,← prev]
    exact and_congr_right fun ht ↦ advance h hi ⟨j,hj⟩ ht

def answer (b : Vec ℤ p) (h : Retained T w D) : Value :=
  if integral b h then withResult (.vec k fun i ↦ (result b h i).input) else noResult

end GroupOptimization.GroupConstrainedIP.RowBound
