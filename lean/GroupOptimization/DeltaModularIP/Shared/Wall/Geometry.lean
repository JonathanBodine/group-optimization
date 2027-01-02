import GroupOptimization.DeltaModularIP.Shared.BoxGrid.BoxModels
import GroupOptimization.DeltaModularIP.Shared.Subdivision.PathBalance

/-! # The trimmed elementary wall with private subdivision vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Subdivision Grid Replication Interior

variable {E I V : Type} {U : Space E} {n m r p k D : ℕ} {e : Edge (2*r)}

/-- Coordinates run from 1 to 2r and 1 to r. The bottom left leaf
and the top leaf at the end determined by the parity of r are omitted. -/
def kept (r : ℕ) (v : Vertex (2*r)) : Prop :=
  1 ≤ v.1.val ∧ 1 ≤ v.2.val ∧ v.2.val ≤ r ∧
  ¬ (v.1.val = 1 ∧ v.2.val = 1) ∧
  ¬ (v.2.val = r ∧ v.1.val = (if r % 2 = 0 then 1 else 2*r))

def edge (r : ℕ) (e : Edge (2*r)) : Prop :=
  kept r (left e) ∧ kept r (right e) ∧
    ((left e).1 = (right e).1 → ((left e).1.val + (left e).2.val) % 2 = 1)

abbrev Link (r : ℕ) := {e : Edge (2*r) // edge r e}
abbrev Site (r : ℕ) := {v : Vertex (2*r) // kept r v}

def lo (r : ℕ) (e : Link r) : Site r := ⟨left e.val,e.property.1⟩
def hi (r : ℕ) (e : Link r) : Site r := ⟨right e.val,e.property.2.1⟩

def elementary (r : ℕ) := tension (ZMod 2) (lo r) (hi r)

def WallOn (U : Space E) (r : ℕ) := On U (lo r) (hi r)

end GroupOptimization.DeltaModularIP.Shared.Wall

end
