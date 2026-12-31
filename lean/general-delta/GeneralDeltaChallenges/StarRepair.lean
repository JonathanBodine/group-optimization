import GeneralDeltaChallenges.SignLift
import GeneralDeltaChallenges.Cost

/-! # Cleaning sections by a bounded set of deletions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F : Type} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {D k c h r : ℕ} {S : Set E} {Y : V → Set E} {T B : Finset V}

def clean [Fintype E] (L : Submodule ℚ (E → ℚ)) (W : Space E) (S : Set E) :=
  rho (sectionSpace L S) = 1 ∧ modTwo (sectionSpace L S) = sectionSpace W S

def weight [Fintype E] (L : Submodule ℚ (E → ℚ)) (W : Space E) (c : ℕ) :=
  (rho L - 1) * c + codimSum (modTwo L) W

def budget (D k : ℕ) := 2*k + Nat.log 2 D + 1

def Spending : Prop :=
  ∀ {E : Type} [Fintype E] {D k : ℕ} (L : Submodule ℚ (E → ℚ)) (W : Space E),
    rho L ≤ D → distance (modTwo L) W ≤ k → ∀ S : Set E,
    codimSum (modTwo (project L S)) (project W S) < budget D k ∧
      weight (project L S) (project W S) (budget D k) < D * budget D k

def Improve : Prop :=
  ∀ {E : Type} [Fintype E] {c : ℕ} (L : Submodule ℚ (E → ℚ)) (W : Space E) (S : Set E),
    codimSum (modTwo (project L Sᶜ)) (project W Sᶜ) < c → ¬ clean L W S →
      weight (project L Sᶜ) (project W Sᶜ) c < weight L W c

def domain (Y : V → Set E) (T : Finset V) := {e | ∀ v ∈ T, e ∉ Y v}

def localSet (Y : V → Set E) (T : Finset V) (v : V) :=
  (Subtype.val : domain Y T → E) ⁻¹' Y v

def Reindex : Prop :=
  ∀ {E V : Type} [Fintype E] (Y : V → Set E) (T : Finset V) (v : V)
    (L : Submodule ℚ (E → ℚ)) (W : Space E),
    let P := (localSet Y T v)ᶜ
    let U := project (project L (domain Y T)) P
    let X := project (project W (domain Y T)) P
    let R := domain Y (insert v T)
    rho U = rho (project L R) ∧
      codimSum (modTwo U) X = codimSum (modTwo (project L R)) (project W R)

def Filter : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {D k : ℕ}
    (L : Submodule ℚ (E → ℚ)) (W : Space E), rho L ≤ D → distance (modTwo L) W ≤ k →
    ∀ (Y : V → Set E) (B : Finset V), ∃ T : Finset V,
    Disjoint T B ∧ T.card ≤ D * budget D k ∧
    ∀ v ∉ B ∪ T, clean (project L (domain Y T)) (project W (domain Y T)) (localSet Y T v)

end GroupOptimization.GeneralDeltaIP.StarRepair
