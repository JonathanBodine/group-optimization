import GeneralDeltaChallenges.Paper3WallProgramGraph
import GeneralDeltaIP.Paper3.SubwallGain
import GroupOptimization.Minimization.Selection
import GroupOptimization.Tape.Tables

/-! # Indexed encodings for the balanced grid construction in Theorem 3.16 -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

def lines {n m : ℕ} {z : Bits (Tile n)} {u : Bits (Place n)} (H : Lines z u m) :=
  Value.vec (m+1) fun i ↦ .vec (2*n+1) fun x ↦ .idx (H.h i x.val)

def plane {n : ℕ} (u : Bits (Vertex n)) :=
  Value.vec (n+1) fun x ↦ .vec (n+1) fun y ↦ .bit (decide (u (x,y) ≠ 0))

def regions {n m : ℕ} (R : Vertex m → Set (Vertex n)) :=
  Value.vec (m+1) fun i ↦ .vec (m+1) fun j ↦ .vec (n+1) fun x ↦
    .mask (Finset.univ.filter fun y ↦ (x,y) ∈ R (i,j))

def tiles {n : ℕ} (w : Bits (Tile n)) (b c : Bool) :=
  Value.vec n fun i ↦ .vec n fun j ↦ .bit (decide (w ((i,b),(j,c)) ≠ 0))

def Physical : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {z : ∀ i, Bits (Edge (2*n i))},
    (∀ i, 8*m i < n i) → SP E (fun i ↦ .idx (m i)) →
    (∀ b c : Bool, SP E (fun i ↦ tiles (z i ∘ labels) b c)) →
    ∃ (p : ∀ i, Bits (Vertex (2*n i))) (R : ∀ i, Vertex (m i) → Set (Vertex (2*n i))),
      SP E (fun i ↦ plane (p i)) ∧ SP E (fun i ↦ regions (R i)) ∧
      ∀ i, Model left right {e | difference (2*n i) (p i) e = z i e}
        (left : Edge (m i) → Vertex (m i)) right (R i)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
