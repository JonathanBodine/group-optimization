import GeneralDeltaChallenges.DetourWeave

/-! # Counting observations with a parity constraint -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

def DoubleCount : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (S : Set V),
    Thin A S 1 →
    (∀ v ∈ S, column A v ≠ 0 ∧ (∑ i, A i v) = 0) → 2*S.ncard ≤ Fintype.card I

def BinaryLimit : Prop :=
  ∀ p n : ℕ, ∃ h b : ℕ, ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I]
    (a z : E → V) (A : I → Bits V) (S : Set V),
    Switch.Even A → Mobile a z S h → ¬ HasMinor (system a z A) (Clique.gradient p) →
    Thin A S n → (∀ v ∈ S, column A v ≠ 0 ∧ (∑ i, A i v) = 0) →
      2*S.ncard ≤ Fintype.card I + b

def FewMissing : Prop :=
  ∀ {F V I : Type} [Fintype F] [Fintype V] [Fintype I] (U : Relations.Rel F I)
    (C : I → V → ℚ) (S : Set V) (y : V → Bits I) (n k : ℕ),
    finrank (ZMod 2) (U ⊓ LinearMap.ker (phys F I) : Space (F ⊕ I)) ≤ k →
    Thin C S n → (∀ v ∈ S, candidates C v (y v)) →
    (∀ v ∈ S, Sum.elim (0 : Bits F) (y v) ∈ U) → S.ncard ≤ 2^k * n

end GroupOptimization.GeneralDeltaIP.Detour
