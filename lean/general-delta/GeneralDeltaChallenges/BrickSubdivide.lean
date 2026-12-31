import GeneralDeltaChallenges.BrickHex

/-! # Transferring rectangular arrays through arbitrarily long paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision

def strands {d : I → ℕ} (f : Steps d → E) (i : I) := f '' (Sigma.fst ⁻¹' {i})

def expanded {d : I → ℕ} (f : Steps d → E) (b : J → Set I) (j : J) :=
  f '' (Sigma.fst ⁻¹' b j)

def Expand : Prop :=
  ∀ {E I : Type} [Fintype I] (m n h : ℕ) (b : Fin m × Fin n → Set I)
    (d : I → ℕ) (f : Steps d → E), Injective f → ArrayOn b →
    (∀ j, (b j).ncard ≤ h) → (∀ i, ∃ j, i ∈ b j) →
      ArrayOn (expanded f b) ∧ Paths (strands f) (expanded f b) h

def Subdivide : Prop :=
  ∀ {E I V C : Type} [Fintype E] [Fintype I] [Fintype C]
    (U : Space E) (a z : I → V) (d : I → ℕ) (f : Steps d → E)
    (m n h w : ℕ) (b : Fin m × Fin n → Set I) (c : Fin m × Fin n → C),
    Injective f → copies U f = paths (ZMod 2) a z d →
    ArrayOn b → (∀ j, (b j).ncard ≤ h) → (∀ i, ∃ j, i ∈ b j) →
    Cycles (tension (ZMod 2) a z) b c →
    Nat.card C*w < m → Nat.card C*w < n →
    1 ≤ limit w (Nat.card C) h → 3 * limit w (Nat.card C) h < Nat.card I →
      Flag.Tangle U w (Small (strands f) (limit w (Nat.card C) h)) ∧ w < branchWidth U

end GroupOptimization.GeneralDeltaIP.Brick
