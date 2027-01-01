import GeneralDeltaIP.AstraWalks.Separate

/-! # The local ring and its polynomial representations -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
open MvPolynomial Finset
open scoped Classical

variable {I K : Type} [Field K] {M : Set I}
variable {d : Diff I K} {p q : Poly I K} {f : Rat I K}

def valid (M : Set I) (f : Rat I K) (p q : Poly I K) :=
  zeroAt M q ≠ 0 ∧ f * liftP q = liftP p

theorem valid_poly (p : Poly I K) : valid M (liftP p) p 1 := by
  simp [valid,zeroAt,rep]

theorem valid.add {g : Rat I K} {a b : Poly I K}
    (h : valid M f p q) (k : valid M g a b) :
    valid M (f+g) (p*b+a*q) (q*b) := by
  refine ⟨by simpa only [zeroAt,rep,map_mul] using mul_ne_zero h.1 k.1,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,← h.2,← k.2]
  ring

theorem valid.mul {g : Rat I K} {a b : Poly I K}
    (h : valid M f p q) (k : valid M g a b) :
    valid M (f*g) (p*a) (q*b) := by
  refine ⟨(h.add k).1,?_⟩
  rw [map_mul,map_mul,← h.2,← k.2]
  ring

def localRing (K : Type) [Field K] (M : Set I) : Subring (Rat I K) where
  carrier := {f | regular M f}
  zero_mem' := ⟨0,1,by simp⟩
  one_mem' := ⟨1,1,by simp⟩
  add_mem' := by
    rintro f g ⟨p,q,h⟩ ⟨a,b,k⟩
    exact ⟨_,_,valid.add h k⟩
  mul_mem' := by
    rintro f g ⟨p,q,h⟩ ⟨a,b,k⟩
    exact ⟨_,_,valid.mul h k⟩
  neg_mem' := by
    rintro f ⟨p,q,h,e⟩
    exact ⟨-p,q,h,by rw [map_neg,neg_mul,e]⟩

abbrev Local (K : Type) [Field K] (M : Set I) := ↥(localRing K M)

theorem representation (x : Local K M) : ∃ p q, valid M (x : Rat I K) p q := x.property

theorem poly (p : Poly I K) : liftP p ∈ localRing K M := ⟨p,1,valid_poly p⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
