import GeneralDeltaChallenges.DisplaySegment

/-! # Recombining approximations in the original coordinate order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def outside (X : Finset (Fin n)) : Fin Xᶜ.card ≃ ↥((↑X : Set (Fin n))ᶜ) :=
  (Xᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight (fun _ ↦ mem_compl))

def assemble (X : Finset (Fin n)) (V : Rational X.card) (Y : Rational Xᶜ.card) : Rational n :=
  cutSum (↑X) (Replication.copies V (X.orderIsoOfFin rfl).symm)
    (Replication.copies Y (outside X).symm)

def JoinCost : Prop :=
  ∀ {n : ℕ} (L : Rational n) (X : Finset (Fin n)) (p q : Bool)
    (V : Rational X.card) (Y : Rational Xᶜ.card),
    codimSum L (assemble X V Y) ≤ 2 * cutOrder L (↑X) +
      codimSum (segment L X p) V + codimSum (segment L Xᶜ q) Y

def JoinCap : Prop :=
  ∀ {n : ℕ} (X : Finset (Fin n)) (V : Rational X.card) (Y : Rational Xᶜ.card),
    rho (assemble X V Y) = rho V * rho Y

end GroupOptimization.GeneralDeltaIP.DisplayTree
