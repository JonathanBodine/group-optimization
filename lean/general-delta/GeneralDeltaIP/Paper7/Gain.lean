import GeneralDeltaIP.KeepGain.Results
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Linear rank bound for incompatible cuts

Use a maximum absolute determinant basis among the separating
functionals, as in the paper. Each functional has coefficients
in [-1,1] in this basis.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet

open Gain Terrain Finset Matrix Module
open scoped Classical

variable {t r : ℕ}

private theorem diagonal (f : Fin t → (Fin r → ℝ) →ₗ[ℝ] ℝ) (e : Fin t → Fin r → ℝ)
    {B : ℝ} (hb : 0 ≤ B) (row : ∀ i, ∑ j, |f i (e j)| ≤ B) :
    ∑ i, |f i (e i)| ≤ (r : ℝ)*B := by
  obtain ⟨ι,k,inj,span,ind⟩ := exists_linearIndependent' ℝ f
  let _ : Finite ι := Finite.of_injective k inj
  let _ := Fintype.ofFinite ι
  have rank : Fintype.card ι ≤ r := by
    simpa [finrank_linearMap_self,finrank_pi] using ind.fintype_card_le_finrank
  let L : (ι → ℝ) →ₗ[ℝ] ((Fin r → ℝ) →ₗ[ℝ] ℝ) :=
    { toFun := fun h ↦ ∑ j, h j • f (k j)
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,mul_smul] }
  have coord (i) : ∃ h, L h = f i := by
    have mem : f i ∈ Submodule.span ℝ (Set.range (f ∘ k)) := by
      rw [span]
      exact Submodule.subset_span ⟨_,rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun _).mp mem
  choose h repr using coord
  let M (g : ι → Fin t) : Matrix ι ι ℝ := of (h ∘ g)
  have iden : M k = 1 := by
    ext i j
    have zero : L (h (k i) - (1 : Matrix ι ι ℝ) i) = 0 := by
      rw [map_sub,repr]
      simp [L,Matrix.one_apply]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind _ zero j)
  obtain ⟨g,_,best⟩ := exists_max_image univ (fun g ↦ |(M g).det|) ⟨k,mem_univ _⟩
  have pos : 0 < |(M g).det| := by
    apply lt_of_lt_of_le _ (best k (mem_univ _))
    simp [iden]
  have basis := linearIndependent_rows_of_det_ne_zero (abs_pos.mp pos)
  have gen : Submodule.span ℝ (Set.range (M g).row) = ⊤ :=
    basis.span_eq_top_of_card_eq_finrank' (by simp)
  have major (i) : |f i (e i)| ≤ ∑ j, |f (g j) (e i)| := by
    have mem : h i ∈ Submodule.span ℝ (Set.range (M g).row) := by rw [gen]; trivial
    obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp mem
    change ∑ j, c j • h (g j) = h i at eq
    have co (j) : |c j| ≤ 1 := by
      have changed : M (Function.update g j i) = (M g).updateRow j (h i) := by
        ext a b
        by_cases same : a = j
        · subst a
          simp [M]
        simp [M,same,Function.update_of_ne,updateRow_ne]
      have det := (M g).det_updateRow_sum j c
      change ((M g).updateRow j (∑ l, c l • h (g l))).det = c j • (M g).det at det
      rw [eq,← changed,smul_eq_mul] at det
      have mx := best (Function.update g j i) (mem_univ _)
      rw [det,abs_mul] at mx
      exact (mul_le_mul_iff_left₀ pos).mp (by rwa [one_mul])
    have val := congrArg L eq
    rw [map_sum,repr] at val
    simp only [map_smul,repr] at val
    rw [← val,LinearMap.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [LinearMap.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (co j)
  apply (sum_le_sum (fun i _ ↦ major i)).trans
  rw [sum_comm]
  apply (sum_le_sum (fun j _ ↦ row (g j))).trans
  simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rank : (Fintype.card ι : ℝ) ≤ r) hb

theorem retain {N h b : ℕ} {δ H : ℝ} (pos : 0 < δ) (small : δ ≤ 1/2)
    (large : 1 ≤ H) (enough : (r : ℝ)*(1 + (b : ℝ)*H) < (t : ℝ)*δ)
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) (S A : Fin t → Finset (Fin N))
    (overlap : Overlap A b) (fix : ∀ i, Modify T F (S i) (A i) δ H)
    (z : Fin N → ℝ) (supp : On F z) (box : ∀ i ∈ F, 2*δ ≤ z i ∧ z i ≤ 1/2)
    (ker : realMatrix T *ᵥ z = 0) :
    ∃ i y, On (S i) y ∧ Load y H ∧ realMatrix T *ᵥ y = 0 ∧
      realMatrix W *ᵥ y = realMatrix W *ᵥ z := by
  have hH : 0 ≤ H := zero_le_one.trans large
  by_contra fail
  choose f e err bound strict using fun i ↦
    forceOne T W pos small large (fix i) supp box ker (fun v ↦ fail ⟨i,v⟩)
  have rows (i) : ∑ j, |f i (realMatrix W *ᵥ e j)| ≤ 1 + (b : ℝ)*H :=
    smallError T F A H hH overlap e err ((f i).comp (realMatrix W).mulVecLin) (bound i)
  have le := diagonal f (fun j ↦ realMatrix W *ᵥ e j) (by positivity) rows
  have lo : ∑ _i : Fin t, δ ≤ ∑ i, |f i (realMatrix W *ᵥ e i)| :=
    sum_le_sum fun i _ ↦ (strict i).le.trans (le_abs_self _)
  exact enough.not_ge (by simpa using lo.trans le)

end GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet
