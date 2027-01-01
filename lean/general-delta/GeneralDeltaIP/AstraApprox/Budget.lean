import GeneralDeltaIP.AstraApprox.Center
import GeneralDeltaIP.ShoreSpectrum.Results
import GeneralDeltaIP.DisplayJoin.Results
import GeneralDeltaIP.Binary.Duality

/-! # Theorem B. Accounting for distance and products of primitive minors. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Route

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)



def cost := 2 * Hub.rate + 8

theorem charge {x y d : ℕ} (west : x < d) (east : y < d) (sum : x + y ≤ d) :
    2 * (2 + 2*d) + cost * x^2 + cost * y^2 ≤ cost * d^2 := by
  have pos : 1 ≤ d := by omega
  have slack : x^2 + y^2 + d ≤ d^2 := by
    by_cases h : x+y < d
    · have lb := Nat.mul_le_mul h (show x+y ≤ d by omega)
      nlinarith [Nat.mul_le_mul h (le_refl d)]
    have a : 1 ≤ x := by omega
    have b : 1 ≤ y := by omega
    nlinarith [Nat.pow_le_pow_left sum 2,Nat.mul_le_mul_right y a,Nat.mul_le_mul_left x b]
  have paid : 2*(2+2*d) ≤ cost*d := by
    unfold cost
    rw [add_mul]
    omega
  convert (Nat.add_le_add_left paid (cost*x^2 + cost*y^2)).trans
    (show cost*x^2 + cost*y^2 + cost*d ≤ cost*d^2 by
      simpa only [mul_add] using Nat.mul_le_mul_left cost slack) using 1
  omega

open Cap ThreeRead
open private dyadic_join from GeneralDeltaIP.ShoreSpectrum.Results

theorem bounds {n m q : ℕ} {out : Fin n → Value} {e : Fin m → Fin n} {R : Rational m}
    (h : Factors out e q R) : rho R ≤ 2^q ∧ dyadic R := by
  induction h with
  | empty R =>
    have bot : R = ⊥ := eq_bot_iff.mpr fun x _ ↦ funext fun i ↦ Fin.elim0 i
    rw [bot,rho_bot,pow_zero,dyadic,spectrum_bot]
    refine ⟨le_rfl,?_⟩
    rintro a (rfl : a = 1)
    exact ⟨0,rfl⟩
  | one p F _ _ cap pow _ =>
    cases p <;> simpa [polar,dyadic] using And.intro cap pow
  | sum X _ _ l r =>
    refine ⟨?_,dyadic_join X l.2 r.2⟩
    rw [joinCap,pow_add]
    exact Nat.mul_le_mul l.1 r.1

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Route
