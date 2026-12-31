import GeneralDeltaChallenges.RegularHop
import GeneralDeltaChallenges.RegularCost

/-! # Turning a least-order cut into a smaller request -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical


variable {n : ℕ}

def permitted (U : Space n) (b : ℕ) :=
  stuck U b ∧ ¬ either U (b+1)

def TakeCut : Prop :=
  ∀ {b h : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {A : ∀ i, Mat (n i)} {S : ∀ i, Finset (Fin (n i))},
    BitData src (fun i ↦ SignTable.source (A i)) → BitData src (fun i ↦ .mask (S i)) →
    (∀ i, stuck (space (A i)) b) → (∀ i, least (space (A i)) (S i)) →
    (∀ i, ¬ Regular (upper (space (A i)) (S i)ᶜ)) →
    BitRun src (fun i ↦ hop (space (A i)) b h)

def TakeLeast : Prop :=
  ∀ {b h : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {A : ∀ i, Mat (n i)},
    BitData src (fun i ↦ SignTable.source (A i)) →
    (∀ i, permitted (space (A i)) b) →
    BitRun src (fun i ↦ hop (space (A i)) b h)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
