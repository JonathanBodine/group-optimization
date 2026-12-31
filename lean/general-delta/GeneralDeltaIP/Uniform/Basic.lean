import GeneralDeltaChallenges.Uniform
import GeneralDeltaIP.Cap.Bounds
import Challenges.GroupConstrainedIP.MinorSets

/-! # A rank-order promise without computing the content

For independent rows of cap one every nonzero maximal minor has the
same magnitude. Multiplying both sides by three avoids all excluded
parameters of Paper II even for content two.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pricing

open Matrix Polyhedra IP GroupConstrainedIP

variable {p n : ℕ} {A : Mat ℤ p n}

theorem uniform_magnitude (h : LinearIndependent ℚ (overQ A).row)
    (hc : Cap.AtMost (Cap.rowSpace A) 1) (I : Fin p → Fin p) (J : Fin p → Fin n)
    (hd : (A.submatrix I J).det ≠ 0) :
    |(A.submatrix I J).det| = (Cap.content A : ℤ) := by
  have hi : Function.Injective I := by
    by_contra hI
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hI
    exact hd (det_zero_of_row_eq hne (by ext k; simp [hij]))
  let σ := Equiv.ofBijective I (Finite.injective_iff_bijective.mp hi)
  have he : (A.submatrix I J).det =
      (Equiv.Perm.sign σ : ℤ) * (A.submatrix id J).det :=
    det_permute σ (A.submatrix id J)
  have hp : Cap.Presents A (Cap.rowSpace A) := ⟨h,rfl⟩
  have hn := (Cap.normalized_ne_zero_iff A J).mpr
    (Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul (he ▸ hd)))
  have ho := hp.atMost_iff.mp hc J
  rw [← Int.natCast_natAbs,he,Int.natAbs_mul,Int.natAbs_of_isUnit (Units.isUnit _),one_mul]
  change (Cap.magnitude A J : ℤ) = _
  rw [← Cap.content_mul_normalized,show Cap.normalized A J = 1 by omega,mul_one]

theorem uniform_rank (h : LinearIndependent ℚ (overQ A).row) :
    (overQ A).rank = p := by
  rw [rank_eq_finrank_span_row,finrank_span_eq_card h,Fintype.card_fin]

theorem uniform_rank_order (h : LinearIndependent ℚ (overQ A).row)
    (hc : Cap.AtMost (Cap.rowSpace A) 1) :
    RankOrderPromise ((3 : ℤ) • A) := by
  have hs : overQ ((3 : ℤ) • A) = (3 : ℚ) • overQ A := by
    ext i j
    simp [overQ]
  unfold RankOrderPromise
  rw [hs,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    uniform_rank h]
  by_cases hz : p = 0
  · subst p
    exact ⟨0,by norm_num [PermittedParameter],fun I J ↦ .inr (.inl (by simp [det_fin_zero]))⟩
  let a : ℤ := 3^p * (Cap.content A : ℤ)
  have ha : 3 ≤ a := by
    have hp : Cap.Presents A (Cap.rowSpace A) := ⟨h,rfl⟩
    have ht : (3 : ℤ) ≤ 3^p := by
      simpa using pow_le_pow_right₀ (show (1 : ℤ) ≤ 3 by norm_num) (Nat.pos_of_ne_zero hz)
    exact ht.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hp.content_pos))
  refine ⟨a,by simp [PermittedParameter]; omega,fun I J ↦ ?_⟩
  change InMinorSet a ((3 : ℤ) • A.submatrix I J).det
  rw [det_smul,Fintype.card_fin]
  by_cases hd : (A.submatrix I J).det = 0
  · exact .inl (by rw [hd,mul_zero])
  refine .inr (.inr (.inl ?_))
  rw [abs_mul,uniform_magnitude h hc I J hd,abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3^p),
    abs_of_nonneg (by omega : 0 ≤ a)]

/-- Neither the group nor the box or the objective is altered. -/
def tripleEquations (J : Center.Data) : Center.Data :=
  ⟨J.p,J.n,J.L,⟨(3 : ℤ) • J.sys.T,(3 : ℤ) • J.sys.b,J.sys.lower,J.sys.upper⟩,J.c⟩

theorem tripleEquations_correct (J : Center.Data) (z : Answer J.n) :
    (tripleEquations J).problem.Correct z ↔ J.problem.Correct z := by
  have cancel (x y : Vec ℤ J.p) : (3 : ℤ) • x = (3 : ℤ) • y ↔ x = y := by
    simp only [funext_iff,Pi.smul_apply,smul_eq_mul,mul_right_inj' (by norm_num : (3 : ℤ) ≠ 0)]
  have ray (x : Vec ℤ J.p) : (3 : ℤ) • x = 0 ↔ x = 0 := by
    simpa only [smul_zero] using cancel x 0
  have scale (x : Vec ℤ J.n) :
      ((3 : ℤ) • J.sys.T) *ᵥ x = (3 : ℤ) • (J.sys.T *ᵥ x) := by
    rw [Matrix.smul_mulVec]
  have hf : (tripleEquations J).problem.Feasible = J.problem.Feasible := by
    funext x
    apply propext
    exact and_congr (and_congr ((congrArg (· = (3 : ℤ) • J.sys.b) (scale x)).to_iff.trans
      (cancel _ _)) Iff.rfl) Iff.rfl
  have hr : (tripleEquations J).problem.Recession = J.problem.Recession := by
    funext x
    apply propext
    exact and_congr ((congrArg (· = 0) (scale x)).to_iff.trans (ray _)) Iff.rfl
  rw [IP.Instance.Correct,hf,hr]
  rfl

end GroupOptimization.GeneralDeltaIP.Pricing
