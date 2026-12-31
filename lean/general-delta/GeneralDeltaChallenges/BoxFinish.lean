import GeneralDeltaChallenges.BoxPricing

/-! # Translating the group target and combining rounding branches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Box

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open Clause (Literal)

variable {n m : ℕ} (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n)

def shift (t : Fin n → ℤ) : Labelling.{0} n :=
  { L with r := L.r - tag L.γ (floor t) }

def recover (t : Fin n → ℤ) (a : Reply (Fin n)) : Result n :=
  ⟨a.ok,choose t (fun i ↦ decide (i ∈ a.chosen))⟩

def close (t x : Fin n → ℤ) := ∀ i, |t i - 2 * x i| ≤ 1

def localBest (t : Fin n → ℤ) (a : Result n) :=
  valid C L a ∧ ∀ x, feasible C L x → close t x → succeeds w a x

def FromBits : Prop :=
  ∀ {n : ℕ} (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n)
    (t : Fin n → ℤ) (a : Reply (Fin n)),
    Clause.answer (rounding C t) w (shift L t) a → localBest C w L t (recover t a)

def above (x y : Result n) := y.ok → succeeds w x y.x

def results (v : Fin m → Result n) := Value.vec m fun i ↦ (v i).encode

def first (v : Fin m → Result n) (a : Result n) :=
  (a.ok → ∃ j, v j = a) ∧ ∀ j, above w a (v j)

def Finalize : Prop :=
  ∀ {n m : ℕ} (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n) (g : ℕ)
    (d : Fin m → Literal (Fin n) → ℤ) (t : Fin m → Fin n → ℤ)
    (v : Fin m → Result n) (a : Result n), L.m ≤ g →
    (∀ x, holds C x → ∀ P : Finset (Literal (Fin n)), P.card ≤ 12 * (g - 1) →
      ∃ j, d j = limits C x P) →
    (∀ j, (∃ y, region C (d j) y) → best C (d j) (tilt C.k w) (grid (t j))) →
    (∀ j, localBest C w L (t j) (v j)) → first w v a → correct C w L a

end Box

end GroupOptimization.GeneralDeltaIP.Stable
