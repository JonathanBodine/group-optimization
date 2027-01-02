import TrimodularChallenges.Tangent

/-! # The inherited lattice premise in Corollary 10.2

At the original fractional vertex take all positions as leaves and put
unit weight on each coordinate vector. Half the leaf sum attains the
relaxed inequality exactly. The stronger inequality kills every term.

This tests dropping integrality in the local TangentInstance.Valid
formulation only. The manuscript's specialization inherits integrality
of t − s and the sampling applications establish it separately.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Issues.TangentIntegrality

open Circuits Matrix Finset Function Filter
open scoped Classical

abbrev A (k : ℕ) : TangentInstance where
  ι := Fin (k+1)
  κ := Unit
  τ := Fin (k+1)
  n := k+1
  D := 1
  F := Matrix.of fun _ _ ↦ 1/3
  γ := fun _ ↦ 1
  S := Set.univ
  v := 0
  J := univ
  ℓ := 0
  r := fun i ↦ Pi.single i 1
  w := fun _ ↦ 1

variable (k : ℕ)

theorem real_D : realMat (A k).D = 1 := by
  ext i j
  simp [A,realMat,Matrix.one_apply]

/-- Expand along an identity row. A minor using only the loose row
has order at most one unless two selected rows coincide. -/
theorem rows : MassRows (A k).D (A k).F (A k).γ := by
  refine ⟨inferInstance,fun j ↦ ⟨j,fun y ↦ by rw [real_D,one_mulVec]⟩,
    ?_,fun _ _ ↦ ⟨0,by norm_num [A]⟩,⟨0,by norm_num [A]⟩⟩
  intro n f g
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hf : Injective f
    case neg =>
      unfold Injective at hf
      push Not at hf
      obtain ⟨i,j,h,e⟩ := hf
      rw [det_zero_of_row_eq e (by ext; simp [h]),abs_zero]
      exact zero_le_one
    by_cases hg : Injective g
    case neg =>
      unfold Injective at hg
      push Not at hg
      obtain ⟨i,j,h,e⟩ := hg
      rw [det_zero_of_column_eq e (by intro; simp [h]),abs_zero]
      exact zero_le_one
    by_cases h : ∃ i a, f i = .inl a
    case neg =>
      have he (i) : f i = .inr () := by
        rcases hi : f i with a|u
        · exact (h ⟨i,a,hi⟩).elim
        rfl
      have hn : n = 0 := by
        by_contra hn
        have eq := hf ((he 0).trans (he ⟨1,by omega⟩).symm)
        exact zero_ne_one (congrArg Fin.val eq)
      subst n
      rw [det_fin_one,submatrix_apply,he]
      norm_num [stacked,A]
    obtain ⟨i,a,h⟩ := h
    obtain ⟨j,hj⟩ : ∃ j, ∀ l, l ≠ j → g l ≠ a := by
      by_cases hx : ∃ j, g j = a
      · obtain ⟨j,hx⟩ := hx
        exact ⟨j,fun l hl h' ↦ hl (hg (h'.trans hx.symm))⟩
      exact ⟨0,fun l _ h' ↦ hx ⟨l,h'⟩⟩
    rw [det_succ_row _ i, sum_eq_single j]
    · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
        (ih (f ∘ i.succAbove) (g ∘ j.succAbove))
      simp [h,stacked,realMat,Matrix.one_apply,A]
      split <;> norm_num
    · intro l _ hl
      simp [h,stacked,realMat,Ne.symm (hj l hl),A]
    · simp

theorem valid : (A k).Valid := by
  refine ⟨rows k,?_,?_,?_,Set.subset_univ _,?_,le_rfl,fun _ ↦ zero_le_one,?_,?_,?_⟩
  · norm_num [InQ3,A]
  · intro d hp hn
    have h (i) := (hp.1 i).1
    have h' (i) := (hn.1 i).1
    have hd : realMat (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) = 1 := real_D k
    simp only [hd,one_mulVec,zero_add,zero_sub,
      Pi.neg_apply,neg_nonneg] at h h'
    exact funext fun i ↦ le_antisymm (h' i) (h i)
  · rintro ⟨u,hu,ht⟩
    have hz : u = 0 := realVec_injective (by simpa [A] using hu)
    norm_num [TargetResidue,hz] at ht
  · simp [A]
  · intro j _ i
    simp [A,Matrix.one_apply]
    split <;> norm_num
  · intro j _
    unfold TangentInstance.leafSum
    rw [real_D]
    simp [A,LinearMap.sum_apply,Pi.single_apply]
  · norm_num [TangentInstance.oldPrice,A]

def t := (1/2 : ℝ) • (A k).leafSum

theorem tight_unit (i : (A k).τ) :
    (A k).tight (realVec ((A k).r i)) = realVec (Sum.elim ((A k).r i) (fun _ ↦ 0)) := by
  ext j
  unfold TangentInstance.tight
  rw [real_D]
  cases j <;> norm_num [A,Matrix.mulVec,dotProduct,Matrix.one_apply]

theorem nonintegral : ¬ (A k).integral (t k - (A k).leafSum) := by
  intro h
  obtain ⟨a,ha⟩ := h _ (Set.subset_univ _) ⟨_, (tight_unit k 0).symm⟩
  simp only [t,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    (valid k).units 0 zero_lt_one] at ha
  have he : 2 * a = -1 := by
    exact_mod_cast (show 2 * (a : ℝ) = -1 by linarith)
  omega

theorem forced_zero (E : Finset (A k).ι)
    (h : ∀ y, (A k).onFace y → 0 ≤ (A k).tight y → (A k).survives E y →
      (A k).leafSum y ≤ t k y) : (A k).retained E = 0 := by
  apply sum_eq_zero
  intro j _
  split
  · next hj =>
    have hp : 0 ≤ (A k).tight (realVec ((A k).r j)) := by
      rw [tight_unit]
      intro i
      cases i <;> simp [A,Pi.single_apply]
      split <;> norm_num
    have hh := h _ (Set.subset_univ _) hp hj
    norm_num [t,(valid k).units j zero_lt_one] at hh
  · rfl

theorem counterexample :
    (∀ k, (A k).Valid) ∧
    Tendsto (fun k ↦ ∑ j, (A k).w j) atTop atTop ∧
    (∀ k, ¬ (A k).integral (t k - (A k).leafSum)) ∧
    (∀ k y, (A k).onFace y → 0 ≤ (A k).tight y →
      1/2 * (A k).leafSum y ≤ t k y + 0 * (A k).oldPrice y) ∧
    (∀ k E, (∀ y, (A k).onFace y → 0 ≤ (A k).tight y → (A k).survives E y →
      (A k).leafSum y ≤ t k y) → (A k).retained E = 0) := by
  refine ⟨valid,?_,nonintegral,fun k y _ _ ↦ by simp [t],forced_zero⟩
  have ht : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono _ ht
  intro k
  simp [A]

end GroupOptimization.TrimodularIP.Issues.TangentIntegrality
