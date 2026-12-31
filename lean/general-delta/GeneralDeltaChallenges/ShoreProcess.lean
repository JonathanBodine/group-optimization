import GeneralDeltaChallenges.ShoreBoth

/-! # Applying a conversion independently to all leaves of a product -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def Process (P Q : Gain.Encoding) : Prop :=
  ∀ {Ω : Type} {src z : Ω → Value} {n : Ω → ℕ} {L : ∀ i, Rational (n i)},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i ↦ .idx (n i)) →
    BitData src z → (∀ i, P (n i) (L i) (z i)) → BitRun src (fun i ↦ Q (n i) (L i))

def LiftProcess : Prop :=
  ∀ {P Q : Gain.Encoding}, Process P Q → ∀ h, Process (products P h) (products Q h)

def Structure : Prop :=
  ∀ t, Process (nucleus t) (nearby t (t+5))

def comparisons (t h : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ R, products (nearby t (t+5)) h n R y ∧ codimSum L R ≤ loss t h

def Convert : Prop :=
  ∀ D t h, Gain.ConvertAt (prepared t h) (comparisons t h) D

def FromOriginal : Prop :=
  ∀ D a, Gain.ConvertAt (Gain.closeDisplay a) (comparisons (level D a) (level D a)) D

end GroupOptimization.GeneralDeltaIP.Shore
