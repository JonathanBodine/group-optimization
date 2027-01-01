import GeneralDeltaChallenges.AstraPackingUniform
import GeneralDeltaChallenges.SingleGain

/-! # Fractional packing forced by width for an arbitrary integral equation block -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

def PositiveMarked (T : Matrix (Fin h) (Fin N) ℤ) (c : Fin N → ℤ) (p : ℕ) (y : Fin N → ℤ) :=
  Circuits.Circuit (Circuits.null T) y ∧ 0 ≤ y ∧ ¬ (p : ℤ) ∣ c ⬝ᵥ y

/-- The loads count the incidence of a coordinate in the circuit support.
The primitive coefficients themselves can exceed one. -/
def Packs (P : (Fin N → ℤ) → Prop) (b : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → Fin N → ℤ) (w : ι → ℝ),
    (∀ i, P (x i)) ∧ (∀ i, 0 ≤ w i) ∧
      (∀ j, (∑ i, if x i j = 0 then 0 else w i) ≤ 1) ∧ b ≤ ∑ i, w i

def normHeight (A : Matrix (Fin N) (Fin h) ℤ) : ℕ :=
  let vals := fun i : Fin h → Fin N ↦ (A.submatrix i id).det.natAbs
  univ.sup vals / univ.gcd vals

/-- The full-minor bound d can exceed the maximum. Height is the maximum
absolute full minor divided by the gcd, using the transpose convention. -/
def MarkedWidth : Prop :=
  ∀ {N h r d p : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    0 < r → MaxMinors (fromRows T W) d → p.Prime → d < p → normHeight Tᵀ < p →
    ∀ (w : ℝ) (a : Fin r → ℤ), Wide (continuousGains T W) w → (∃ i, ¬ (p : ℤ) ∣ a i) →
      Packs (PositiveMarked T (a ᵥ* W) p) (3*w / (2*((4 : ℝ)^r-1)*d))

end GroupOptimization.GeneralDeltaIP.AstraPacking