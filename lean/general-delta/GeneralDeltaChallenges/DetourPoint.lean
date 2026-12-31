import GeneralDeltaChallenges.DetourDeletion

/-! # Odd integral tests of the columns of rational readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

def column {K : Type} (B : I → V → K) (v : V) : I → K := fun i ↦ B i v

def point (a z : E → V) (v : V) :=
  diff (ZMod 2) a z (Pi.single v 1)

variable [Fintype I]

def detected (C : I → V → ℚ) (v : V) :=
  ∃ (b : I → ℤ) (k : ℤ), (k : ZMod 2) ≠ 0 ∧ (∑ i, (b i : ℚ) * C i v) = k

def candidates (C : I → V → ℚ) (v : V) (y : Bits I) :=
  y ≠ 0 ∧ (∀ i, C i v = 0 → y i = 0) ∧ ((∑ i, C i v) = 0 → (∑ i, y i) = 0)

def ReducePoint : Prop :=
  ∀ {E V I : Type} [Fintype V] [Fintype I] (a z : E → V) (e : E) (C : I → V → ℚ)
    (v : V), detected C v →
      ∃ (c : ZMod 2) (y : Bits I), candidates C v y ∧
        Sum.elim (c • point (rest e a) (rest e z) v) y ∈ modTwo (model a z e C)

end GroupOptimization.GeneralDeltaIP.Detour
