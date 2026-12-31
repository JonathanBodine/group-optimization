import GeneralDeltaChallenges.CapPrunePivot
import GeneralDeltaChallenges.CapPruneStable

/-! # Retaining a prescribed binary minor on a cap-one rational projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Prune Block Detour

variable {E V I J M : Type} {n m d k : ℕ} {L : Submodule ℚ (E → ℚ)}
    {S P W D R : Set E} {U X : Space E} {Y : Space I}

def IsGood (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  Copies F B ∧ Shrink F B ∧ Stable F B

def Advance (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  ∀ d m : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    rho L ≤ d → HasMinor (modTwo L) (B n) →
      ∃ S : Set E, (rho (project L S) < rho L ∨ rho (project L S) ≤ 1) ∧
        HasMinor (modTwo (project L S)) (B m)

def Contains (L : Submodule ℚ (E → ℚ)) (Y : Space I) :=
  ∃ (M : Type) (_ : Fintype M) (f : M → E), Injective f ∧
    rho (copies L f) ≤ 1 ∧ HasMinor (modTwo (copies L f)) Y

def Keep (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  ∀ d m : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    rho L ≤ d → HasMinor (modTwo L) (B n) → Contains L (B m)

def Step : Prop :=
  ∀ (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)), IsGood F B → Advance F B

def Stop : Prop :=
  ∀ (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)), IsGood F B → Keep F B

def GridCase : Prop := Keep Grid.Edge Grid.gradient

def ConeCase : Prop := Keep Cone cone

end GroupOptimization.GeneralDeltaIP.CapPrune
