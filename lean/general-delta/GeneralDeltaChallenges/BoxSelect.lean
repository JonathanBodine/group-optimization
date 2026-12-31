import GeneralDeltaChallenges.BoxJump

/-! # Selecting an array of separated jumps using two finite pigeonhole arguments -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

def turn (b : Bool) (v : Vertex n) : Vertex n := if b then v.swap else v

def full (n : ℕ) : Box n n := ⟨0,0,by simp,by simp⟩

def JumpAt {p : ℕ} (a z : E → Vertex n) (d : ℕ) (i j : Fin (p+1)) (t : Fin (d+1)) :=
  let r := tileStart 0 d i
  let c := tileStart 0 d j
  ∃ v w e, join a z e v w ∧
    (r ≤ v.1.val ∧ v.1.val ≤ r+d) ∧ (r ≤ w.1.val ∧ w.1.val ≤ r+d) ∧
    (c ≤ v.2.val ∧ v.2.val ≤ c+d) ∧ (c ≤ w.2.val ∧ w.2.val ≤ c+d) ∧
    v.1.val < r+t.val ∧ r+t.val < w.1.val

def Rotation : Prop :=
  ∀ {E : Type} {n : ℕ} (a z : E → Vertex n) (b : Bool), Ordinary a z →
    Ordinary (turn b ∘ a) (turn b ∘ z) ∧
    LinearMap.range (Clique.cuts (turn b ∘ a) (turn b ∘ z)) = LinearMap.range (Clique.cuts a z)

def Identify : Prop :=
  ∀ {E : Type} {d k : ℕ} (a z : E → Vertex (size d k)) (i j : Fin (k+1)),
    ¬ Safe a z (tile (full (size d k)) (i,j)) →
    ∃ b : Bool, ∃ t : Fin (d+1),
      JumpAt (turn b ∘ a) (turn b ∘ z) d (turn b (i,j)).1 (turn b (i,j)).2 t

def BandsOfJumps : Prop :=
  ∀ {E : Type} {d k p : ℕ} (a z : E → Vertex (size d k)) (t : Fin (d+1))
    (r c : Fin (p+1) ↪o Fin (k+1)), (∀ i j, JumpAt a z d (r i) (c j) t) →
    ∃ (R C : Bands (size d k) p), ∃ h, Stops R h ∧ Jumps a z R C h

def SafeSquare : Prop :=
  ∀ p d, ∃ n : ℕ, ∀ {E : Type} (a z : E → Vertex n), Ordinary a z →
    ¬ HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p) →
    ∃ B : Box n d, Safe a z B

def LocalSquare : Prop :=
  ∀ p d m, ∃ n : ℕ, ∀ {E : Type} (a z : E → Vertex n), Ordinary a z →
    ¬ HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p) →
    (∃ B : Box n d, Local a z B) ∨ HasMinor (LinearMap.range (Clique.cuts a z)) (Prune.cone m)

end GroupOptimization.GeneralDeltaIP.BoxGrid
