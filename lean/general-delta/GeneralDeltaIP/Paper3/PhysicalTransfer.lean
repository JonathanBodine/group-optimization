import GeneralDeltaIP.Paper3.PhysicalBridge

/-! # Substituting the chosen crossing edges in the tile data -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

open OddPivot Bridge Paint

variable {Ω : Type} {E : Env Ω} {v d n : Ω → ℕ}
    {a b : ∀ i, Fin (d i) → Fin (v i)}
    {R : ∀ i, Vertex (2*n i) → Set (Fin (v i))} {z : ∀ i, Bits (Fin (d i))}
    {p : ∀ i, Bits (Fin (v i))}

theorem trackCode (G : ∀ i, Model (a i) (b i) Set.univ left right (R i))
    (A : SP E fun i ↦ indices (a i)) (B : SP E fun i ↦ indices (b i))
    (r : SP E fun i ↦ bags (R i)) (l h : Bool) {x y : ∀ i, Fin (n i)}
    (X : SP E fun i ↦ .idx (x i).val) (Y : SP E fun i ↦ .idx (y i).val) :
    SP E fun i ↦ .idx (pick (hit (G i) (labels ((x i,l),(y i,h))))).val := by
  let t (i) : Tile (n i) := ((x i,l),(y i,h))
  have hc (i) : ((Diamond.corner (t i)).1.val+(Diamond.corner (t i)).2.val)%2 = 0 := by
    simp [t,Diamond.corner,edgeCoord]
    split_ifs <;> omega
  have hm (i) : ((middle (t i)).1.val+(middle (t i)).2.val)%2 = 0 := by
    simp [t,middle,midCoord]
    omega
  obtain ⟨u,w⟩ := pointCode hc r.len (edgeCode l X) (edgeCode h Y)
  obtain ⟨s,q⟩ := pointCode hm r.len (midCode l X) (midCode h Y)
  refine A.len.selectIndex (R := fun i ↦ joins (a i) (b i) (R i)
    (left (labels (t i))) (right (labels (t i))))
    (fun i ↦ hit (G i) (labels (t i))) fun _ g e ↦ ?_
  exact (joinsCode (A.pull g) (B.pull g) (r.pull g) e (u.pull g) (w.pull g)
    (s.pull g) (q.pull g)).iff fun i ↦ flipped (t i.1) _

theorem transferCode (G : ∀ i, Model (a i) (b i) Set.univ left right (R i))
    (width : SP E fun i ↦ .idx (n i))
    (A : SP E fun i ↦ indices (a i)) (B : SP E fun i ↦ indices (b i))
    (r : SP E fun i ↦ bags (R i))
    (W : SP E fun i ↦ BinaryCode.vector (z i)) (P : SP E fun i ↦ BinaryCode.vector (p i))
    (l h : Bool) :
    SP E fun i ↦ tiles (transfer (G i) (z i) (p i) ∘ labels) l h := by
  refine width.vec fun _ g x ↦ (width.pull g).vec fun _ m y ↦ ?_
  have k := m.trans g
  have e := trackCode (fun i ↦ G i.1.1) (A.pull k) (B.pull k) (r.pull k) l h (x.pull m) y
  exact gainCode (A.pull k) (B.pull k) (W.pull k) (P.pull k) e

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
