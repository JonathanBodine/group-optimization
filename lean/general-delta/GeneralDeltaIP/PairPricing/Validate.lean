import GeneralDeltaIP.PairPricing.Parts

/-! # Offering the sum of the two minimizers

The representative used to compute the right sides may have had
fractional entries. We test the original equations before returning
the combined word. A failed test certifies the entire branch empty.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Duo

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {J : Base} {A : Duo J.n} {I : Box J.n} {c x y : Fin J.n → ℤ}
  {u : ∀ d, Fin (A.part d).h → ℤ} {j : Fin J.L.m} {out : Value}

def Wins (R : Base) (B : Box R.n) (v w : Fin R.n → ℤ) : Prop :=
  R.feasible B w ∧ ∀ y, R.feasible B y → v ⬝ᵥ w ≤ v ⬝ᵥ y

theorem Reads.missing (support : A.Supported) (read : A.Reads J u) (d : Bool)
    (no : ¬ ∃ z, (request J A u j d).feasible (A.box d I) z) :
    Offer J A I c j noResult :=
  .inl ⟨rfl,fun ⟨_,hx,hj⟩ ↦ no ⟨_,read.part_ok support hx hj d⟩⟩

theorem Reads.validated (support : A.Supported) (read : A.Reads J u)
    (space : rowSpace J.T = A.space)
    (hx : Wins (request J A u j false) (A.box false I) c x)
    (hy : Wins (request J A u j true) (A.box true I) c y) :
    (J.T *ᵥ (x+y) = J.f → Offer J A I c j (withResult (.integerVector (x+y)))) ∧
    (J.T *ᵥ (x+y) ≠ J.f → Offer J A I c j noResult) := by
  obtain ⟨inBox,ok,both⟩ := pieces support hx.1 hy.1
  constructor
  · intro eq
    refine .inr ⟨x+y,rfl,⟨inBox,eq,ok⟩,fun v hv hj ↦ ?_⟩
    have bound : c ⬝ᵥ x + c ⬝ᵥ y ≤ c ⬝ᵥ A.keep false v + c ⬝ᵥ A.keep true v :=
      add_le_add (hx.2 _ (read.part_ok support hv hj false))
        (hy.2 _ (read.part_ok support hv hj true))
    rwa [← dotProduct_add,← dotProduct_add,sum_keep] at bound
  exact fun ne ↦ .inl ⟨rfl,fun ⟨_,hv,_⟩ ↦ ne (read.recover space both hv.2.1)⟩

end GroupOptimization.GeneralDeltaIP.Gain.Duo
