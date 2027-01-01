import GeneralDeltaChallenges.AstraWalksRational

/-! # Separating the variables retained in the coefficient field -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
open MvPolynomial Finset
open scoped Classical

variable {I K : Type} [Field K] {M : Set I}
variable {d : Diff I K} {p q : Poly I K} {f : Rat I K}

abbrev rep (M : Set I) (p : Poly I K) := separate K M p
abbrev zeroAt (M : Set I) (p : Poly I K) := constantCoeff (rep M p)

def restore (K : Type) [Field K] (M : Set I) : Poly M (other K M) →ₐ[other K M] Rat I K :=
  aeval (fun i ↦ liftP (X i.val))

@[simp] theorem split_X (M : Set I) (i : I) :
    separate K M (X i) = splitVar K M i := aeval_X _ _

@[simp] theorem split_C (M : Set I) (x : K) :
    separate K M (C x) = C (algebraMap K (other K M) x) := aeval_C _ _

@[simp] theorem restore_const (x : other K M) :
    restore K M (C x) = x := aeval_C _ _

theorem restore_rep (M : Set I) (p : Poly I K) : restore K M (separate K M p) = liftP p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [split_C,restore_const]
    exact (IsScalarTower.algebraMap_apply K (Poly I K) (Rat I K) a)
  | add p q a b => rw [map_add,map_add,a,b,map_add]
  | mul_X p i a =>
    rw [map_mul,map_mul,a,map_mul,split_X]
    congr 1
    unfold splitVar
    split
    · exact aeval_X _ _
    exact restore_const _

theorem split_deriv (p : Poly I K) (i : M) :
    pderiv i (separate K M p) = separate K M (pderiv i.val p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    have d : pderiv i (separate K M (X j)) = separate K M (pderiv i.val (X j)) := by
      by_cases e : j = i.val
      · subst j
        simp [splitVar,i.property]
      rw [pderiv_X_of_ne e,map_zero,split_X,splitVar]
      split
      · exact pderiv_X_of_ne (fun h ↦ e (congrArg Subtype.val h))
      exact pderiv_C
    rw [map_mul,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,hp,d]

theorem constant [CharZero K] (h : ∀ i ∈ M, pderiv i p = 0) :
    separate K M p = C (zeroAt M p) := by
  refine MvPolynomial.coe_injective _ _ (MvPowerSeries.pderiv.ext ?_ ?_)
  · intro i
    rw [MvPowerSeries.pderiv_coe,MvPowerSeries.pderiv_coe,split_deriv,h i i.property,
      map_zero,pderiv_C]
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff,coeff_coe,coeff_coe,
      ← constantCoeff_eq,← constantCoeff_eq,constantCoeff_C]

theorem fixed [CharZero K] (h : ∀ i ∈ M, pderiv i p = 0) :
    (zeroAt M p : Rat I K) = liftP p := by
  rw [← restore_rep M p,constant h,restore_const]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
