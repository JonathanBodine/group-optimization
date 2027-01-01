import GeneralDeltaChallenges.AstraWalksMosaic

/-! # The rooted wall threshold and the anchored fence alternative -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}


open LinkageWall RootedWall

def wallState (W : WallSubdivision D q) (x : State V) :=
  ∃ a d : WallVert q, ∃ h : (CylindricalWall q).Adj a d, x ∈ (W.arcPath h).verts

def wallArc (W : WallSubdivision D q) (x y : State V) :=
  ∃ a d : WallVert q, ∃ h : (CylindricalWall q).Adj a d, (W.arcPath h).toDirWalk.HasArc x y

def Rooted (W : WallSubdivision D q) (Ω : Finset V → Finset (State V)) (s : ℕ) :=
  ∀ X : Finset V, X.card < s → ∃ i, ∀ x ∈ ringVertices W i, x ∈ Ω X

def fenceSize (g b : ℕ) := 3*marginSize g b * boxCount g b

def sectorThreshold (g b r w : ℕ) :=
  let L := marginSize g b
  max (2*orderSize g b+2*L+1)
    (2*L + (10*pieces g (faults b)+10)*max (r+1+2*L) (w*g^(2*r)+2*L))

def Sector : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G) (Ω : Finset V → Finset (State V)) (b a w q : ℕ),
    let g := Fintype.card G
    let L := marginSize g b
    let P := budget g (faults b)
    2 ≤ g → fenceSize g b+2*L ≤ 2*a → max (P+1) (fenceSize g b) ≤ w →
    sectorThreshold g b (2*a) w ≤ q →
    Family f γ Ω (orderSize g b - 1) →
    ∀ {D : Digraph (State V)} (N : Named f D) (W : WallSubdivision D q),
      (∀ x, wallState W x → ¬wallState W (mate x)) → Rooted W Ω (orderSize g b) →
      ∃ (φ : State V → G) (F : Mosaic D (2*a) w) (pos : 0 < 2*a) (B : Fin (boxCount g b) → Box (2*a) w),
        Potential φ ∧ (∀ x y, F.Arc x y → wallArc W x y) ∧ F.Blank (N.cost (shift f γ φ)) ∧
        F.nailProperty Ω L L P ∧ Separated B L L L ∧
        ∀ i, (B i).standard L L i.val ∧ Usable F pos f (B i) (faults b)

namespace AnchorSize

variable (g b : ℕ)

def r1 := fenceSize g b+2*marginSize g b
def w1 := budget g (faults b)+1+fenceSize g b
def Q := sectorThreshold g b (r1 g b) (w1 g b)
def L := orderSize g b + (orderSize g b-1)*wallBound (Q g b)
def v := 201*(L g b + faults b + orderSize g b + 1)
def n0 := 12*v g b + 12
def n :=
  let h := 3*marginSize g b
  let u := n0 g b
  1+u*(v g b+2*faults b+2*h) +
    (u.factorial * 2^u)^2 * (4*v g b+4*faults b+2*h+1)
def n3 := boxCount g b+2*n0 g b
def pad := 4*(L g b+faults b+marginSize g b+3)
def r3 := 2*pad g b+3*marginSize g b*n3 g b
def w3 := max (101*n g b+1) (3*marginSize g b*n3 g b)
def height := r3 g b+4*n g b+4
def width := w3 g b*g^(2*r3 g b)

end AnchorSize

def Anchored (F : Mosaic D r w) (pos : 0 < r) (Ω : Finset V → Finset (State V)) (n : ℕ) :=
  ∀ X : Finset V, X.card ≤ n →
    (univ.filter fun j ↦ F.top pos j ∉ Ω X ∨ F.bottom pos j ∉ Ω X).card ≤ 100*X.card

def AnchoredFence : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G) (Ω : Finset V → Finset (State V)) (b : ℕ),
    let g := Fintype.card G
    let L := marginSize g b
    let P := budget g (faults b)
    2 ≤ g → Family f γ Ω (AnchorSize.n g b) →
    ∀ {D : Digraph (State V)} (_ : Named f D)
      (F₀ : Mosaic D (AnchorSize.height g b) (AnchorSize.width g b)) (pos : 0 < AnchorSize.height g b),
      Anchored F₀ pos Ω (AnchorSize.n g b) →
      ∃ (φ : State V → G) (D' : Digraph (State V)) (N : Named f D') (r w τ : ℕ)
        (F : Mosaic D' r w) (pos : 0 < r) (B : Fin (boxCount g b) → Box r w),
        Potential φ ∧ L ≤ τ ∧ F.Blank (N.cost (shift f γ φ)) ∧ F.nailProperty Ω τ τ P ∧
        Separated B L τ τ ∧ ∀ i, Usable F pos f (B i) (faults b)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
