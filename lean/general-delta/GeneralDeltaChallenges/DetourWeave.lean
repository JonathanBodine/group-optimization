import GeneralDeltaChallenges.DetourPoint

/-! # Extending some readings to an even binary system -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

variable {U : Relations.Rel E I}

def Compatible (a z : E → V) (U : Relations.Rel E I) (S : Set V) (y : V → Bits I) :=
  ∀ v ∈ S, Sum.elim (point a z v) (y v) ∈ U

def Weave : Prop :=
  ∀ {E V I : Type} [Fintype V] (a z : E → V) (U : Relations.Rel E I) (S : Set V)
    (y : V → Bits I) (o : V), o ∉ S → Compatible a z U S y →
      ∃ A : I → Bits V, Switch.Even A ∧ (∀ v ∈ S, column A v = y v) ∧
        ∀ w : Bits V, diff (ZMod 2) a z w ∈ U.map (phys E I) →
          Sum.elim (diff (ZMod 2) a z w) (applyRows A w) ∈ U

def Near : Prop :=
  ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V)
    (U : Relations.Rel E I) (A : I → Bits V) (b : ℕ),
    finrank (ZMod 2) U = finrank (ZMod 2) (tension (ZMod 2) a z) →
    distance (U.map (phys E I)) (tension (ZMod 2) a z) ≤ b →
    Switch.Even A → Tied a z Set.univ →
    (∀ w : Bits V, diff (ZMod 2) a z w ∈ U.map (phys E I) →
      Sum.elim (diff (ZMod 2) a z w) (applyRows A w) ∈ U) →
      distance (system a z A) U ≤ b

end GroupOptimization.GeneralDeltaIP.Detour
