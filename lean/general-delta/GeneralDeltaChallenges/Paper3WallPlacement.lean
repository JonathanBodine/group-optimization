import GeneralDeltaChallenges.Paper3Configurations
import GeneralDeltaChallenges.Paper3WallPatch
import GeneralDeltaChallenges.FencesSetup

/-!
# Configuration witnesses for Theorem 3.21

The shared Plane and Layered tests are accompanied by stronger geometry.
In the disk certificate the rim edges are drawn along the ordered gaps.
The witness for the interior graph omits precisely these edges.
In the layered certificate the actual ordinary interface is computed
from the labels. Grid contraction is specified by disjoint branch sets.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations WallGraph Scenery
open scoped Classical

variable {E V : Type}

def Rimmed [Fintype E] (n : ℕ) (W : Relations.Space E) (S : Set E) : Prop :=
  ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (d m : ℕ) (G : Scene E V)
    (p : Fin (d+1) → V) (r : Fin (d+1) → E) (H : Set E) (c d' : E → F)
    (q : Fin (d+1) → F) (R A : ℕ → Set V)
    (y : Fin (m+1) → V) (e : Fin (m+1) → E) (t : Bits F),
    W = total G ∧ G.rim = Set.range p ∧ 2 ≤ d ∧ Carve.Loop G.a G.b G.graph p r ∧
    Tied G.a G.b G.graph (vertices G.a G.b G.graph) ∧
    G.graph = H ∪ Set.range r ∧ Disjoint H (Set.range r) ∧
    Faces.Witness G.a G.b H p c d' q ∧
    Tiers.Stack G.a G.b H p c d' q R A n ∧
    (∀ i, 0 < i → i ≤ n+1 → 2 ≤ (R i).ncard) ∧
    Set.range y = R (n+1) ∧ Carve.Page G.a G.b H p c d' q y e t (A (n+1)) ∧
    S = Tiers.inside c d' H t e

def common (G : Scene E V) (S : Set E) (o : V) :=
  (vertices G.a G.b S ∩ vertices G.a G.b (G.graph \ S)) \ {o}

def ConnectedLevels (n : ℕ) (W : Relations.Space E) (S : Set E) : Prop :=
  ∃ (m : ℕ) (V : Type) (_ : Fintype V) (d : ℕ) (G : Scene E V) (p : Fin (d+1) → V)
    (D : Set V) (H : Set E) (f : V → ℕ) (o : V) (t : Fin (m+1) → V)
    (R : Option (Grid.Vertex m) → Set V) (B : Set V),
    n = m+1 ∧ W = total G ∧ Scenery.Divide G S p D ∧
    Terrace.Layered G S p H {o}ᶜ f o t R ∧
    (∀ v, f v ≤ 3*n) ∧ S = Fences.high G f (3*n) ∧
    Terrace.Rows G.a G.b (G.graph \ S) {o}ᶜ f (3*n) ∧
    common G S o ⊆ B ∧ B ⊆ {o}ᶜ ∧ (∀ v ∈ B, f v = 3*n) ∧ Tied G.a G.b S B ∧
    Model G.a G.b S Cylinder.src Cylinder.dst R ∧ R none = {o} ∧
    (∀ i, Disjoint B (R (some i)))

def Configured [Fintype E] (disk : Bool) (n : ℕ) (W : Relations.Space E) (S : Set E) :=
  if disk then Plane n W S ∧ Rimmed n W S
  else Layered n W S ∧ ConnectedLevels n W S

end GroupOptimization.GeneralDeltaIP.Paper.S3
