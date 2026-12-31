import GeneralDeltaChallenges.RepairCollapse
import GeneralDeltaChallenges.RepairTable

/-! # Extracting a pair display and controlling its linear map -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def vanishing (T : Relations.Rel E M) :=
  (T ⊓ LinearMap.ker (marks E M)).map (phys E M)

def display (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) : Relations.Rel E M :=
  U.comap (phys E M) ⊓ LinearMap.ker (marks E M - f.comp (phys E M))

def DisplaySpec : Prop :=
  ∀ {E M : Type} (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    let T := display U f
    Faithful T ∧ domain T = U ∧ vanishing T = U ⊓ LinearMap.ker f ∧
    ∀ x, x ∈ T ↔ phys E M x ∈ U ∧ marks E M x = f (phys E M x)

def PinMarks : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (A : Set M),
    PairGen T → PairGen (center T (Sum.inr '' A))

def ClearVertical : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M) (k : ℕ),
    Faithful T → distance T R ≤ k → PairGen R →
    ∃ Q ≤ R, Faithful Q ∧ PairGen Q ∧ domain Q = domain R ∧
      vanishing Q = vanishing R ∧ distance R Q ≤ k

def MapCorrection : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (R Q : Relations.Rel E M) (k : ℕ),
    distance (display U f) R ≤ k → Q ≤ R → Faithful Q →
    ∃ g, Q = display (domain Q) g ∧ finrank (ZMod 2) (LinearMap.range (f-g)) ≤ k

def DisplayRepair [Fintype M] (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (k : ℕ) :=
  ∃ (V : Space E) (g : Bits E →ₗ[ZMod 2] Bits M), Pair.Mapping V g ∧
    distance (display U f) (display V g) ≤ 2*k ∧ distance U V ≤ k ∧
    distance (U ⊓ LinearMap.ker f) (V ⊓ LinearMap.ker g) ≤ k ∧
    finrank (ZMod 2) (LinearMap.range (f-g)) ≤ k

def Extract : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (k : ℕ),
    repair (display U f) k → DisplayRepair U f k

def DisplayBound : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (k : ℕ),
    EvenMarks (display U f) → tableCost (display U f) k →
    DisplayRepair U f (repairCost (3*k))

end GroupOptimization.GeneralDeltaIP.PairRepair
