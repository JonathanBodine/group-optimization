import GeneralDeltaChallenges.AstraWalksRational
import GroupOptimization.EP.CharacterCut

/-! # Differentiating down to a denominator independent of the marked variables -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
open MvPolynomial Finset
open scoped Classical

variable {I K : Type} [Field K] {M : Set I}
variable {d : Diff I K} {p q : Poly I K} {f : Rat I K}

open private GainGraphs.extendDerivation from GroupOptimization.EP.CharacterCut

theorem exists_partial (I K : Type) [Field K] : ∃ d : Diff I K, Partial d := by
  choose δ h using fun i : I ↦ GainGraphs.extendDerivation (F := Rat I K)
    (MvPolynomial.pderiv i (R := K))
  exact ⟨δ,h⟩

theorem inj : Function.Injective (liftP (I := I) (K := K)) :=
  IsFractionRing.injective _ _

theorem nz (h : q ≠ 0) : liftP q ≠ 0 := by
  exact (map_ne_zero_iff _ inj).mpr h

theorem drop {i : I} (h : pderiv i q ≠ 0) : (pderiv i q).totalDegree < q.totalDegree := by
  have bound (m) (hm : m ∈ (pderiv i q).support) : (m.sum fun _ e ↦ e)+1 ≤ q.totalDegree := by
    have c := mem_support_iff.mp hm
    rw [coeff_pderiv] at c
    have z := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul c))
    simpa [Finsupp.sum_add_index',Finsupp.sum_single_index] using z
  obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr (show (pderiv i q).support ≠ ∅ by simpa using h)
  have a := bound m hm
  have b : (pderiv i q).totalDegree ≤ q.totalDegree - 1 :=
    Finset.sup_le (fun n u ↦ Nat.le_sub_one_of_lt (bound n u))
  omega

theorem reduce (diff : Partial d) (h : ∀ i ∈ M, d i f = 0) :
    ∃ p q : Poly I K, q ≠ 0 ∧ f * liftP q = liftP p ∧
      ∀ i ∈ M, pderiv i p = 0 ∧ pderiv i q = 0 := by
  obtain ⟨p,q,hq,e⟩ := IsFractionRing.div_surjective (Poly I K) f
  have n : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have u := ((div_eq_iff (nz n)).mp e).symm
  clear hq e
  induction q using WellFounded.induction (measure totalDegree).wf generalizing p with
  | h q ih =>
    have lower (i) (m : i ∈ M) : f * liftP (pderiv i q) = liftP (pderiv i p) := by
      have t := congrArg (d i) u
      simpa only [Derivation.leibniz,h i m,diff i,smul_eq_mul,mul_zero,add_zero] using t
    by_cases v : ∀ i ∈ M, pderiv i q = 0
    · refine ⟨p,q,n,u,fun i m ↦ ⟨inj ?_,v i m⟩⟩
      rw [← lower i m,v i m,map_zero,mul_zero]
    push Not at v
    obtain ⟨i,m,a⟩ := v
    exact ih _ (drop a) _ a (lower i m)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
