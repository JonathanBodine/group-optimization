import GeneralDeltaChallenges.DetourValues

/-! # Rational readings with one missing edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

variable [Fintype V]

def obs (a z : E → V) (e : E) (C : I → V → ℚ) :
    (V → ℚ) →ₗ[ℚ] (Others e ⊕ I → ℚ) where
  toFun u := Sum.elim (diff ℚ (rest e a) (rest e z) u) (fun i ↦ C i ⬝ᵥ u)
  map_add' u v := by ext (i|i) <;> simp [dotProduct_add]
  map_smul' c u := by ext (i|i) <;> simp [dotProduct_smul]

def model (a z : E → V) (e : E) (C : I → V → ℚ) := LinearMap.range (obs a z e C)

def Neutral (C : I → V → ℚ) := ∀ i, ∑ v, C i v = 0

def pins (a z : E → V) (e : E) (I : Type) (t : V → Option Unit) : Set (Others e ⊕ I) :=
  Sum.inl '' {j : Others e | t (a j.val) = t (z j.val)}

def signal (t : V → Option Unit) : V → ℚ := fun v ↦ if t v = none then 0 else 1

def TwoParameters : Prop :=
  ∀ {E V I : Type} [Fintype V] (a z : E → V) (e : E) (C : I → V → ℚ)
    (t : V → Option Unit), Neutral C → Star a z t →
      finrank ℚ (pinned (model a z e C) (pins a z e I t)) ≤ 2

def Determined : Prop :=
  ∀ {E V I : Type} [Fintype V] (a z : E → V) (e : E) (C : I → V → ℚ),
    Bypass a z e → Neutral C →
      ∀ y ∈ model a z e C, (∀ i : Others e, y (.inl i) = 0) → y = 0

def Observed : Prop :=
  ∀ d : ℕ, ∃ A : Set ℚ, A.Finite ∧
    ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V) (e : E) (C : I → V → ℚ),
    Bypass a z e → Neutral C → rho (model a z e C) ≤ d →
      ∀ t : V → Option Unit, Star a z t → ∀ i, C i ⬝ᵥ signal t ∈ A

def Thin {K : Type} [Zero K] (B : I → V → K) (S : Set V) (n : ℕ) :=
  ∀ i, {v ∈ S | B i v ≠ 0}.ncard ≤ n

def ThinRows : Prop :=
  ∀ d : ℕ, ∃ h n, ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I]
    (a z : E → V) (e : E) (C : I → V → ℚ) (S : Set V),
    Bypass a z e → Neutral C → rho (model a z e C) ≤ d → Mobile a z S h → Thin C S n

end GroupOptimization.GeneralDeltaIP.Detour
