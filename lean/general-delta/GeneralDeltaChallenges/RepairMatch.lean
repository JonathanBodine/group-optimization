import GeneralDeltaChallenges.RepairCollapse

/-! # Matching attainable readings across two shores -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def matchEq (E M : Type) :=
  (marks E M).comp (LinearMap.fst (ZMod 2) (Bits (E ⊕ M)) (Bits (E ⊕ M))) -
    (marks E M).comp (LinearMap.snd (ZMod 2) (Bits (E ⊕ M)) (Bits (E ⊕ M)))

def matchOut (E M : Type) :=
  (phys E M).comp (LinearMap.fst (ZMod 2) (Bits (E ⊕ M)) (Bits (E ⊕ M))) +
    (phys E M).comp (LinearMap.snd (ZMod 2) (Bits (E ⊕ M)) (Bits (E ⊕ M)))

def matching (T R : Relations.Rel E M) :=
  (T.prod R ⊓ LinearMap.ker (matchEq E M)).map (matchOut E M)

def MatchSpec : Prop :=
  ∀ {E M : Type} (T R : Relations.Rel E M) (z : Bits E),
    z ∈ matching T R ↔ ∃ x ∈ T, ∃ y ∈ R,
      marks E M x = marks E M y ∧ z = phys E M x + phys E M y

def MatchCost : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T R T' R' : Relations.Rel E M),
    distance (matching T R) (matching T' R') ≤ distance T T' + distance R R'

def KeepShore : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E) (k : ℕ),
    Pair.Supported (domain T) S → repair T k →
    ∃ R, Pair.Supported (domain R) S ∧ EvenMarks R ∧ PairGen R ∧ distance T R ≤ k

def MatchQuotient : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M)
    (h : Bits M →ₗ[ZMod 2] Bits M),
    LinearMap.ker h = nullMarks T ⊔ nullMarks R → ∀ z, z ∈ matching T R ↔
      ∃ x ∈ T, ∃ y ∈ R, h (marks E M x) = h (marks E M y) ∧ z = phys E M x + phys E M y

def MatchJoin : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M) (S : Set E),
    Pair.Supported (domain T) S → Pair.Supported (domain R) Sᶜ →
    EvenMarks T → PairGen T → EvenMarks R → PairGen R → Pair.Join (matching T R) S

def MatchNear : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M) (S : Set E) (k l : ℕ),
    Pair.Supported (domain T) S → Pair.Supported (domain R) Sᶜ →
    repair T k → repair R l →
    ∃ W, Pair.Join W S ∧ distance (matching T R) W ≤ k + l

end GroupOptimization.GeneralDeltaIP.PairRepair
