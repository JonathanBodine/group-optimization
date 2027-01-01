import GeneralDeltaIP.AstraWalks.Independent
import GeneralDeltaIP.AstraWalks.Quotient

/-! # The full rational-function lemma -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
open MvPolynomial Finset
open scoped Classical

variable {I K : Type} [Field K] {M : Set I}
variable {d : Diff I K} {p q : Poly I K} {f : Rat I K}

def solution [CharZero K] (hd : Partial d) (M : Set I) : Expansion M d where
  domain := localRing K M
  atZero _ := Iff.rfl
  poly p := poly p
  series := series K M
  onPoly p := onPoly p
  injective := injection K M
  independent _ := independent hd
  specialize _ := specializes hd
  derivative := quotient hd
  absent := absent hd

theorem rationalFunctions : RationalFunctions := by
  intro I K _ _
  exact ⟨exists_partial I K,fun _ h ↦ ⟨fun M ↦ ⟨solution h M⟩,fun _ ↦ base h⟩⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
