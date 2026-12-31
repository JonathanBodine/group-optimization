import GeneralDeltaChallenges.TerminalProduct
import GeneralDeltaChallenges.ReadProducts
import GeneralDeltaChallenges.PriceProducts

/-! # Pricing by a readable comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def ReadFrame : Prop := ∀ q, Readable (reported q)

def around (E : Gain.Encoding) (C k : ℕ) : Gain.Encoding := fun n X z ↦
  ∃ R, E n R z ∧ Cap.rho R ≤ C ∧ distance X R ≤ k

def RecoverBasis : Prop :=
  ∀ (E : Gain.Encoding), Readable E → ∀ D C k,
    Gain.ConvertAt (around E C k) (Gain.nearby false E C k) D

def priced (E : Gain.Encoding) : Prop :=
  ∀ C : ℕ, 0 < C → Gain.BasePricing E C

def divisible (E : Gain.Encoding) : Prop :=
  ∀ k d : ℕ, 0 < d → Gain.ClassSplitting (fun n X ↦ ∃ z, E n X z) k d

def Neighborhood : Prop :=
  ∀ (E : Gain.Encoding), Readable E → divisible E → priced E →
    ∀ D C k g, 0 < C → D ≤ C → Gain.BasePricingAt (around E C k) D g

def ReduceProducts : Prop :=
  (∀ q h, divisible (products (reported q) h)) →
  (∀ q, priced (reported q)) →
  GeneralDelta ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D)

end GroupOptimization.GeneralDeltaIP.Terminals
