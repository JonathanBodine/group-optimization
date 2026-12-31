import GeneralDeltaChallenges.ShoreProcess
import GeneralDeltaChallenges.DisplayRoute

/-! # Distance and minor spectra of a product of signed spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def signed (q : ℕ) : Gain.Encoding := fun n X y ↦
  ∃ (p : Bool) (z : Value), supplied q n (polar p X) z ∧ y = .pair (.bit p) z

def qBound (t : ℕ) := exponent t (t+5)
def shift (t h : ℕ) := 2^h * (2 * radius t (t+5))
def total (t h : ℕ) := loss t h + shift t h

def Shift : Prop :=
  ∀ t h n L y, products (nearby t (t+5)) h n L y →
    ∃ R, products (signed (qBound t)) h n R y ∧ codimSum L R ≤ shift t h

def Spectrum : Prop :=
  ∀ q h n R y, products (signed q) h n R y →
    Cap.rho R ≤ 2^(2^h*q) ∧ ThreeRead.dyadic R

def target (t h : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ R, products (signed (qBound t)) h n R y ∧ codimSum L R ≤ total t h

def SignedProgram : Prop :=
  ∀ D a, Gain.ConvertAt (Gain.closeDisplay a) (target (level D a) (level D a)) D

def GeneralRoute : Prop :=
  (∀ D, 4 ≤ D → ∀ a, Gain.BasePricingAt (target (level D a) (level D a)) D D) →
    GeneralDelta ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D)

end GroupOptimization.GeneralDeltaIP.Shore
