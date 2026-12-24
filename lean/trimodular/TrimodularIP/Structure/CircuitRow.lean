import TrimodularIP.Structure.Minors
import TrimodularIP.Structure.Extreme

/-!
# Evaluating any transformed row on a signed circuit

The test row can be complemented, and the circuit need not be nonnegative.
This is the determinant argument in Lemma 3.2(b), also used for h in §9.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Sites Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {d : ℝ}
  {r : Fin n → ℤ}

theorem signed_circuit_row (hi : HasIdentityRows D) (htu : D.IsTotallyUnimodular)
    (hb : FullMinorBound (stacked D F) d) (hc : Circuit (columns D) (D *ᵥ r)) (i : κ) :
    |(F *ᵥ realVec r) i| ≤ d := by
  obtain ⟨p,hp⟩ := exists_coord hc.elementary.ne
  obtain ⟨f,j,hf,hj,hzero⟩ := adapted (hi.empty htu).full hc.elementary hp
  let B := (realMat D).submatrix f id
  let a : ℝ := realVec (D *ᵥ r) p
  have ha : |a| = 1 := by
    have he := (UnitSpace.of_columns htu).unit _ hc p
    have hn : (D *ᵥ r) p ≠ 0 := by simpa using hp
    have hp' : 1 ≤ |(D *ᵥ r) p| := Int.add_one_le_of_lt (abs_pos.mpr hn)
    change |((D *ᵥ r) p : ℝ)| = 1
    exact_mod_cast le_antisymm he hp'
  have hB : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr (by
      change ((realMat D).submatrix f id).det ≠ 0
      rw [← cast_orderedDet]
      exact_mod_cast hf)
  have h1 : 1 ≤ |B.det| := by
    have hn : 1 ≤ |orderedDet D f| := Int.add_one_le_of_lt (abs_pos.mpr hf)
    unfold B
    rw [← cast_orderedDet]
    exact_mod_cast hn
  have hq : B *ᵥ (a • realVec r) = Pi.single j 1 := by
    rw [mulVec_smul]
    ext k
    change a * (realMat D *ᵥ realVec r) (f k) = _
    rw [← realVec_mulVec,Pi.single_apply]
    by_cases hk : k = j
    · rw [ite_eq_left hk,hk,hj]
      change a * a = 1
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with h|h <;> rw [h] <;> norm_num
    · rw [ite_eq_right hk,hzero k hk,mul_zero]
  let I : Fin n → ι ⊕ κ := update (Sum.inl ∘ f) j (.inr i)
  have eq : (stacked D F).submatrix I id = B.updateRow j (F i) := by
    ext l k
    by_cases hl : l = j <;> simp [I,B,stacked,hl]
  have hm := hb I
  rw [eq,det_replace_single hB hq,dotProduct_smul,smul_eq_mul,abs_mul,abs_mul,ha,one_mul] at hm
  exact (le_mul_of_one_le_left (abs_nonneg _) h1).trans hm

end GroupOptimization.TrimodularIP
