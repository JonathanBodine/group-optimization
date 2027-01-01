import GeneralDeltaChallenges.Paper6ArityTheorem

/-! # Theorem 11.3(ii). Terminal contributions and the one-coordinate row trace. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Paper.S6
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

open Paper.S6.Charts

def coefficients {n p t : ℕ} (P : PortMinor.Part (Fin n) p t) :=
  PortMinor.inject P.a P.b P.u P.v

/-- The displayed trace in the kernel gives the signed terminal contribution.
For a row, the coefficient of a channel is the corresponding difference
of terminal prices. These identities extend linearly to the whole system. -/
def Traces : Prop :=
  ∀ {w n s : ℕ} (U : Wing w n) (b : Fin (w+1) → Flag s), U.Valid →
    (∀ x, coefficients (Splice.part U b) *ᵥ x =
      ∑ j, (overQ (increments U.A) *ᵥ x) j • intVec ℚ (sign (b (U.sites j)))) ∧
    (∀ x, x ᵥ* coefficients (Splice.part U b) =
      (fun j : Fin U.d ↦ price x (b (U.sites j.castSucc)) -
        price x (b (U.sites j.succ))) ᵥ* overQ U.A)

def shortRows {n p : ℕ} (T : Mat ℤ p n) (A : Mat ℤ 1 n) :=
  (Charts.rows T A).submatrix id (Sum.map id (Fin.castSucc : Fin 1 → Fin 2))

def SingleTrace : Prop :=
  ∀ {p n k : ℕ} (T : Mat ℤ p n) (A : Mat ℤ 1 n)
    (e : Fin p ⊕ Fin k ≃ Fin n), Charts.Ready T A e →
    (shortRows T A).IsTotallyUnimodular ∧
    ∀ {R : Type} [CommRing R] (x : Fin n → R) (θ : Fin 1 → R),
      (∃ y, x = y ᵥ* T.map (Int.castRingHom R) + θ ᵥ* A.map (Int.castRingHom R)) ↔
      ∃! z, z ᵥ* (shortRows T A).map (Int.castRingHom R) = Sum.elim x θ

end GroupOptimization.GeneralDeltaIP.Astra.Three
