import GeneralDeltaChallenges.DetourCount

/-! # Transfer from a rational matrix to a binary system of readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

def ModelRank : Prop :=
  ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V) (e : E)
    (C : I → V → ℚ) (d : ℕ), Bypass a z e → Neutral C → rho (model a z e C) ≤ d →
    let U := modTwo (model a z e C)
    let G := tension (ZMod 2) (rest e a) (rest e z)
    finrank (ZMod 2) U = finrank (ZMod 2) G ∧
    distance (U.map (phys (Others e) I)) G ≤ Nat.log 2 d ∧
    finrank (ZMod 2) (U ⊓ LinearMap.ker (phys (Others e) I) : Space (Others e ⊕ I)) ≤ Nat.log 2 d

def Reinsert : Prop :=
  ∀ {E V I : Type} [Fintype V] (a z : E → V) (e : E) (A : I → Bits V),
    copies (system a z A) (Detour.keep e I) = system (rest e a) (rest e z) A

def Reduce : Prop :=
  ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (a z : E → V) (e : E)
    (C : I → V → ℚ) (S : Set V) (o : V) (d n : ℕ), o ∉ S →
    Bypass a z e → Neutral C → rho (model a z e C) ≤ d → Thin C S n →
    (∀ v ∈ S, detected C v ∧ (∑ i, C i v) = 0) →
    ∃ (A : I → Bits V) (Y : Set V), Y ⊆ S ∧ S.ncard ≤ Y.ncard + 2^(Nat.log 2 d)*n ∧
      Switch.Even A ∧ Thin A Y n ∧ (∀ v ∈ Y, column A v ≠ 0 ∧ (∑ i, A i v) = 0) ∧
      distance (copies (system a z A) (Detour.keep e I)) (modTwo (model a z e C)) ≤ Nat.log 2 d

def SparseReadings : Prop :=
  ∀ d p : ℕ, ∃ h b : ℕ, ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I]
    (a z : E → V) (e : E) (C : I → V → ℚ) (S : Set V) (o : V), o ∉ S →
    Bypass a z e → Neutral C → rho (model a z e C) ≤ d →
    ¬ HasMinor (modTwo (model a z e C)) (Clique.gradient p) →
    Mobile a z S h → (∀ v ∈ S, detected C v ∧ (∑ i, C i v) = 0) →
      2*S.ncard ≤ Fintype.card I + b

def OnMinor : Prop :=
  ∀ d p : ℕ, ∃ h b : ℕ, ∀ {E V I F : Type} [Fintype E] [Fintype V] [Fintype I] [Fintype F]
    (a z : E → V) (e : E) (C : I → V → ℚ) (S : Set V) (o : V)
    (L : Submodule ℚ (F → ℚ)), o ∉ S → rho L ≤ d → ¬ HasMinor (modTwo L) (Clique.gradient p) →
    Bypass a z e → Neutral C → HasMinor L (model a z e C) →
    Mobile a z S h → (∀ v ∈ S, detected C v ∧ (∑ i, C i v) = 0) →
      2*S.ncard ≤ Fintype.card I + b

end GroupOptimization.GeneralDeltaIP.Detour
