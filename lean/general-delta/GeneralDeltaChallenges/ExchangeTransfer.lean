import GeneralDeltaChallenges.ExchangePins

/-! # Transferring the two tested lists to rational charges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

open PotentialTable TableCut Mark Switch

variable {T : Relations.Rel F V} {A B : Set V} {Y : Set W} {own : V → W}

variable {L : Submodule ℚ (F ⊕ E → ℚ)} {U : Relations.Rel F E} {H : Set F}

def live [Fintype E] (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F) :=
  (modTwo (off F E ℚ L H)).map (flux F (ZMod 2) a z)

def Compare : Prop :=
  ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V] (a z : E → V)
    (L : Submodule ℚ (F ⊕ E → ℚ)) (T : Relations.Rel F V) (H : Set F) (b : ℕ),
    Balanced a z T → distance (modTwo L) (display a z T) ≤ b →
    distance (live a z (dual L) H) (Block.center T (Sum.inl '' H)) ≤ b + Nat.log 2 (rho L)

def RankControl : Prop :=
  ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V] (a z : E → V)
    (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F), copies L Sum.inr = tension ℚ a z →
    let R := readings a z (dual L) H
    let W := live a z (dual L) H
    (finrank ℚ R ≤ finrank (ZMod 2) W + Nat.log 2 (rho L)) ∧
    (∀ S, Mark.rk W S ≤ finrank ℚ (project R S))

def reserve (b d : ℕ) := 3*b + 4*Nat.log 2 d

def oddAt [Fintype E] (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F) (v : V) :=
  ∃ y ∈ live a z L H, y (.inr v) ≠ 0

def Transfer : Prop :=
  ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V] (a z : E → V)
    (L : Submodule ℚ (F ⊕ E → ℚ)) (T : Relations.Rel F V) (A B : Set V) (d b : ℕ),
    rho L ≤ d → copies L Sum.inr = tension ℚ a z → Balanced a z T →
    distance (modTwo L) (display a z T) ≤ b → trial T A B →
      ∃ H : Set F,
        finrank ℚ (readings a z (dual L) H) ≤ A.ncard + reserve b d ∧
        (∀ w ∈ readings a z (dual L) H, (∀ v ∈ B, w (.inr v) = 0) → w = 0) ∧
        A.ncard ≤ {v ∈ A | oddAt a z (dual L) H v}.ncard + reserve b d

end GroupOptimization.GeneralDeltaIP.PathExchange
