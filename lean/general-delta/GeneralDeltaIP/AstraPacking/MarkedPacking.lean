import GeneralDeltaIP.AstraPacking.Pricing
import GeneralDeltaIP.AstraPacking.Peel
import GeneralDeltaIP.AstraPacking.ExactMinor
import GeneralDeltaIP.ThinLift.Divide

/-! # Turning a small marked level into a packing by nonnegative prices -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Marks
variable {p d : ℕ} {w : ℝ} {a : Fin r → ℤ} {c z q : Fin N → ℤ}

theorem top_full (s : MaxMinors (fromRows T W) d) : Circuits.Full Tᵀ := by
  obtain ⟨I,hi⟩ := s.pivot
  let M := realMatrix (fromRows T W)
  have e : (M.submatrix id I).det ≠ 0 := by
    change (((fromRows T W).submatrix id I).map fun i ↦ (i : ℝ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hi
  have li := (Matrix.linearIndependent_row_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr e))).comp
      Sum.inl Sum.inl_injective
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin h ⊕ Fin r → ℝ) :=
    { toFun := fun x ↦ x ∘ I
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  exact LinearIndependent.of_comp f li

theorem closed (s : MaxMinors (fromRows T W) d) (hp : p.Prime)
    (hd : d < p) (large : normHeight Tᵀ < p)
    {v : Fin r → ℤ} (mark : ¬ (p : ℤ) ∣ a ⬝ᵥ v)
    {η : ℝ} {x : Fin N → ℝ} (box : ∀ i, 0 ≤ x i ∧ x i ≤ η)
    (ht : realMatrix T *ᵥ x = 0) (hw : realMatrix W *ᵥ x = realGain v)
    {b : ℝ} (hb : 0 ≤ b) (scale : b * (d * η) = 1) :
    Packs (PositiveMarked T (a ᵥ* W) p) b := by
  apply fromPrices
  intro c hc
  have eq := stacked_reading (L := 1) (p := v) ht (by simpa using hw)
  obtain ⟨z,m,pos,le,n,ker,k⟩ := preimage s x c _ hc (fun i ↦ (box i).1) eq
  rw [fromRows_mulVec,Nat.cast_one,one_smul] at ker
  have t : T *ᵥ z = 0 := funext fun i ↦ by simpa using congrFun ker (.inl i)
  have u : W *ᵥ z = (m : ℤ) • v := funext fun i ↦ congrFun ker (.inr i)
  have nz : ¬ (p : ℤ) ∣ (a ᵥ* W) ⬝ᵥ z := by
    rw [← dotProduct_mulVec,u,dotProduct_smul,smul_eq_mul]
    intro h
    have dv := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).resolve_right mark
    exact (le.trans_lt hd).not_ge (Nat.le_of_dvd pos (Int.natCast_dvd_natCast.mp dv))
  obtain ⟨y,h,sub⟩ := residue (top_full s) hp large n t nz
  refine ⟨y,h,?_⟩
  have low : (∑ j, if y j = 0 then 0 else c j) ≤ c ⬝ᵥ realGain z := by
    refine sum_le_sum fun j _ ↦ ?_
    change _ ≤ c j * (z j : ℝ)
    have a : 0 ≤ z j := n j
    split
    · exact mul_nonneg (hc j) (by exact_mod_cast a)
    next e =>
      have b := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ j,e⟩))).2
      exact le_mul_of_one_le_right (hc j) (by exact_mod_cast (show 1 ≤ z j by omega))
  have upper : c ⬝ᵥ x ≤ η * ∑ j, c j := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ ↦ by rw [mul_comm η]; exact mul_le_mul_of_nonneg_left (box j).2 (hc j)
  refine (mul_le_mul_of_nonneg_left
    ((low.trans k).trans (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))) hb).trans ?_
  rw [← mul_assoc (d : ℝ),← mul_assoc,scale,one_mul]

end Marks
end GroupOptimization.GeneralDeltaIP.AstraPacking