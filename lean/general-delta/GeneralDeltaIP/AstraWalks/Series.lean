import GeneralDeltaIP.AstraWalks.Regular
import GeneralDeltaIP.AstraWalks.Reduce

/-! # Embedding the regular ring in the formal series ring -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
open MvPolynomial Finset
open scoped Classical

variable {I K : Type} [Field K] {M : Set I}
variable {d : Diff I K} {p q : Poly I K} {f : Rat I K}

def coefficients (K : Type) [Field K] (M : Set I) : Poly I K →+* Series K M :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp (separate K M).toRingHom

theorem coeff0 (p : Poly I K) :
    MvPowerSeries.constantCoeff (coefficients K M p) = zeroAt M p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
  rfl

theorem valid.cancel (h : valid M f p q) {x y : Series K M}
    (e : x * coefficients K M q = y * coefficients K M q) : x = y := by
  have nz : MvPowerSeries.constantCoeff (coefficients K M q) ≠ 0 := by rw [coeff0]; exact h.1
  simpa [mul_assoc,MvPowerSeries.mul_inv_cancel _ nz] using
    congrArg (fun z ↦ z * (coefficients K M q)⁻¹) e

theorem exists_expansion (x : Local K M) :
    ∃ F : Series K M, ∀ p q, valid M x.val p q →
      F * coefficients K M q = coefficients K M p := by
  obtain ⟨a,b,h⟩ := representation x
  have nz : MvPowerSeries.constantCoeff (coefficients K M b) ≠ 0 := by rw [coeff0]; exact h.1
  refine ⟨coefficients K M a * (coefficients K M b)⁻¹,?_⟩
  intro p q k
  have eq : a*q = p*b := by
    apply inj
    rw [map_mul,map_mul,← h.2,← k.2]
    ring
  apply h.cancel
  rw [mul_right_comm _ (coefficients K M q),mul_assoc _ _ (coefficients K M b),
    MvPowerSeries.inv_mul_cancel _ nz,mul_one,← map_mul,eq,map_mul]

def series (K : Type) [Field K] (M : Set I) : Local K M →+* Series K M where
  toFun x := (exists_expansion x).choose
  map_zero' := by
    simpa using (exists_expansion (0 : Local K M)).choose_spec 0 1
      (by simpa using valid_poly (M := M) (0 : Poly I K))
  map_one' := by
    simpa using (exists_expansion (1 : Local K M)).choose_spec 1 1
      (by simpa using valid_poly (M := M) (1 : Poly I K))
  map_add' x y := by
    obtain ⟨p,q,h⟩ := representation x
    obtain ⟨a,b,k⟩ := representation y
    apply (h.add k).cancel
    rw [(exists_expansion (x+y)).choose_spec _ _ (h.add k),map_add,map_mul,map_mul,map_mul,
      ← (exists_expansion x).choose_spec _ _ h,← (exists_expansion y).choose_spec _ _ k]
    ring
  map_mul' x y := by
    obtain ⟨p,q,h⟩ := representation x
    obtain ⟨a,b,k⟩ := representation y
    apply (h.mul k).cancel
    rw [(exists_expansion (x*y)).choose_spec _ _ (h.mul k),map_mul,map_mul,
      ← (exists_expansion x).choose_spec _ _ h,← (exists_expansion y).choose_spec _ _ k]
    ring

theorem law {x : Local K M} (h : valid M x.val p q) :
    series K M x * coefficients K M q = coefficients K M p :=
  (exists_expansion x).choose_spec _ _ h

theorem onPoly (p : Poly I K) :
    series K M ⟨_,poly p⟩ = coefficients K M p := by
  simpa using law (M := M) (x := ⟨_,poly p⟩) (valid_poly p)

set_option synthInstance.maxHeartbeats 80000 in
theorem injection (K : Type) [Field K] (M : Set I) : Function.Injective (series K M) := by
  suffices ∀ x, series K M x = 0 → x = 0 from
    fun x y h ↦ sub_eq_zero.mp (this (x-y) (by rw [RingHom.map_sub,h,sub_self]))
  intro x h
  obtain ⟨p,q,a⟩ := representation x
  have e := law a
  rw [h,zero_mul] at e
  have z := MvPolynomial.coe_eq_zero_iff.mp
    (show (separate K M p : Series K M) = 0 from e.symm)
  have y : liftP p = 0 := by rw [← restore_rep M p,z,map_zero]
  have n : q ≠ 0 := fun u ↦ a.1 (by simp [zeroAt,rep,u])
  exact Subtype.ext ((mul_eq_zero.mp (a.2.trans y)).resolve_right (nz n))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
