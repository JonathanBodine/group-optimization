import GeneralDeltaIP.AstraWalks.Series

/-! # Differentiating an expansion without choosing a formal inverse -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
open MvPolynomial Finset
open scoped Classical

variable {I K : Type} [Field K] {M : Set I}
variable {d : Diff I K} {p q : Poly I K} {f : Rat I K}

private theorem ratio {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (δ : Derivation R S S) {x a b : S} (h : x*b = a) :
    δ x * (b*b) = δ a * b - a * δ b := by
  rw [← h,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem coefficient_deriv (i : M) (p : Poly I K) :
    MvPowerSeries.pderiv i (coefficients K M p) = coefficients K M (pderiv i.val p) := by
  change MvPowerSeries.pderiv i (separate K M p : Series K M) =
    (separate K M (pderiv i.val p) : Series K M)
  rw [MvPowerSeries.pderiv_coe,split_deriv]

theorem quotient (hd : Partial d) (x : Local K M) (i : M) :
    ∃ h : d i x.val ∈ localRing K M,
      series K M ⟨_,h⟩ = MvPowerSeries.pderiv i (series K M x) := by
  obtain ⟨p,q,a⟩ := representation x
  have b : valid M (d i x.val) (pderiv i.val p*q-p*pderiv i.val q) (q*q) := by
    refine ⟨(a.mul a).1,?_⟩
    rw [map_mul,ratio (d i) a.2,hd,hd,map_sub,map_mul,map_mul]
  let h : d i x.val ∈ localRing K M := ⟨_,_,b⟩
  refine ⟨h,b.cancel ?_⟩
  rw [law (x := ⟨_,h⟩) b,map_mul,ratio (MvPowerSeries.pderiv i) (law a),
    coefficient_deriv,coefficient_deriv,map_sub,map_mul,map_mul]

theorem absent (hd : Partial d) (x : Local K M) (i : M)
    (h : NoTerm (series K M x) i) : d i x.val = 0 := by
  obtain ⟨y,e⟩ := quotient hd x i
  have z : MvPowerSeries.pderiv i (series K M x) = 0 := by
    ext n
    rw [MvPowerSeries.coeff_pderiv,h _ (by simp),zero_mul,map_zero]
  have u := injection K M (e.trans (z.trans (map_zero _).symm))
  exact congrArg Subtype.val u

end GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
