import GeneralDeltaIP.AstraWalks.DrumFact
import GeneralDeltaIP.AstraWalks.DrumRoute

/-! # J.5. Zero-label fence from a rooted wall -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}


open Drum

theorem sector : Sector := by
  intro V I G _ _ _ _ f γ Ω b a w q g l P hg hr hw hq fam D N U sheet root
  exact sectorCore g l P (faults b) (orderSize g b) (pieces g (faults b)) (boxCount g b)
    (w*g^(2*(2*a))) (2*a) w q rfl hg rfl rfl rfl rfl
    (margin_hg g b).1 (margin_hg g b).2
    (order_hg g b) (budget_pos g _ hg) hw hr hq fam N U sheet root

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
