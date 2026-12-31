import GeneralDeltaChallenges.BoxRect

/-! # Tiling an internally local square to find an apex or a smaller local square -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

def size (d m : ℕ) := (m+1)*(d+1)+1

def tileStart (r d : ℕ) (i : Fin (m+1)) := r + i.val * (d+1) + 1

def tile (B : Box n (size d m)) (v : Vertex m) : Box n d where
  row := tileStart B.row d v.1
  col := tileStart B.col d v.2
  fitRow := by
    have h := B.fitRow
    unfold size at h
    have t := Nat.mul_le_mul_right (d+1) v.1.isLt
    unfold tileStart
    rw [Nat.succ_mul] at t
    omega
  fitCol := by
    have h := B.fitCol
    unfold size at h
    have t := Nat.mul_le_mul_right (d+1) v.2.isLt
    unfold tileStart
    rw [Nat.succ_mul] at t
    omega

def TilePartition : Prop :=
  ∀ {n d m : ℕ} (B : Box n (size d m)),
    let A := fun i ↦ {v | (tile B i).closed v}
    Separate A ∧ (∀ i, (A i).Nonempty) ∧ (∀ i v, v ∈ A i → B.between v) ∧
    ∀ e, ∃ v ∈ A (left e), ∃ w ∈ A (right e), Adjacent v w

def Safe (a z : E → Vertex n) (B : Box n m) :=
  ∀ e, B.closed (a e) → B.closed (z e) → near (a e) (z e)

def Tiles : Prop :=
  ∀ {E : Type} {n d m : ℕ} (a z : E → Vertex n) (B : Box n (size d m)),
    Ordinary a z → Safe a z B →
    (∃ i, Local a z (tile B i)) ∨ HasMinor (LinearMap.range (Clique.cuts a z)) (Prune.cone m)

end GroupOptimization.GeneralDeltaIP.BoxGrid
