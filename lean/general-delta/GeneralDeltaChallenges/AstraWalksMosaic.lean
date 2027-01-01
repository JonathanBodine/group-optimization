import GeneralDeltaChallenges.AstraWalksAtoms

/-! # Appendix J. Padded fences in elementary paths

The paths are listed by their crossings and the intervening gaps.
A diagonal pair of cells is a crossing, possibly a single state. Distinct
pairs are directed gaps. Only their endpoints may meet another piece,
at the prescribed nails. Indices start at zero.
-/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}



open Atoms

def demand (g : ℕ) := 2*(g-1)
def faults (b : ℕ) := 10*(b+2)
def marginSize (g b : ℕ) := 100*(faults b+demand g+2)
def boxCount (g b : ℕ) := 10*rules g*pieces g (faults b)+10
def orderSize (g b : ℕ) := budget g (faults b)+2*faults b+3

abbrev Cell (r w : ℕ) := Fin r × Fin w

namespace Cell

def Across (a d : Cell r w) := a.1 = d.1 ∧
  if a.1.val % 2 = 0 then a.2.val + 1 = d.2.val else d.2.val + 1 = a.2.val

def Down (a d : Cell r w) := a.1.val + 1 = d.1.val ∧ a.2 = d.2

def Next (a d : Cell r w) := a = d ∨ Across a d ∨ Down a d

end Cell

def Occupies {U : Type} {D : Digraph U} (P : DirPath D) (core : Prop) (x : U) :=
  x ∈ P.verts ∧ (core ∨ x ≠ P.start ∧ x ≠ P.finish)

structure Mosaic (D : Digraph (State V)) (r w : ℕ) where
  recv : Cell r w → State V
  send : Cell r w → State V
  path : ∀ a d : Cell r w, a.Next d → DirPath D
  start : ∀ a d h, (path a d h).start = if a = d then recv a else send a
  stop : ∀ a d h, (path a d h).finish = if a = d then send d else recv d
  single : ∀ a d h e j k x, x ∈ (path a d h).verts → mate x ∉ (path e j k).verts
  unique : ∀ a d h e j k x, Occupies (path a d h) (a = d) x →
    Occupies (path e j k) (e = j) x → a = e ∧ d = j

namespace Mosaic

def On (F : Mosaic D r w) (a d : Cell r w) (x : State V) :=
  ∃ h, Occupies (F.path a d h) (a = d) x

def Uses (F : Mosaic D r w) (x : State V) :=
  ∃ a d h, x ∈ (F.path a d h).verts

def Arc (F : Mosaic D r w) (x y : State V) :=
  ∃ a d h, (F.path a d h).toDirWalk.HasArc x y

def Support (F : Mosaic D r w) (C : Set (Cell r w)) : Set V :=
  {v | ∃ a ∈ C, ∃ d ∈ C, ∃ x, F.On a d x ∧ x.1 = v}

def column (F : Mosaic D r w) (j : Fin w) : Set V := F.Support {a | a.2 = j}
def row (F : Mosaic D r w) (i : Fin r) : Set V := F.Support {a | a.1 = i}

def top (F : Mosaic D r w) (pos : 0 < r) (j : Fin w) := F.recv (⟨0,pos⟩,j)
def bottom (F : Mosaic D r w) (pos : 0 < r) (j : Fin w) := F.send (⟨r-1,by omega⟩,j)

def Blank [Zero G] (F : Mosaic D r w) (c : State V → State V → G) :=
  ∀ x y, F.Arc x y → c x y = 0

def Nails (F : Mosaic D r w) (a : Cell r w) (x : State V) := x = F.recv a ∨ x = F.send a

def nailProperty (F : Mosaic D r w) (Ω : Finset V → Finset (State V))
    (u v p : ℕ) :=
  ∀ X : Finset V, X.card ≤ p → ∃ a : Cell r w, u ≤ a.1.val ∧ a.1.val + v < r ∧
    ∃ x ∈ Ω X, F.Nails a x

end Mosaic

/-- Naming the selected arcs retains the original labels even when
different edges of the signed graph induce parallel directed arcs. -/
structure Named (f : I → Dart V) (D : Digraph (State V)) where
  edge : ∀ {x y}, D.Adj x y → I
  valid : ∀ {x y} (h : D.Adj x y), (f (edge h)).Goes x y

def Named.cost [Zero G] (N : Named f D) (γ : I → G) (x y : State V) :=
  if h : D.Adj x y then γ (N.edge h) else 0

/-- Inclusive intervals of rows and columns. -/
structure Box (r w : ℕ) where
  first : Fin r
  last : Fin r
  left : Fin w
  right : Fin w

namespace Box

def Proper (B : Box r w) (l u v : ℕ) :=
  B.first.val + l ≤ B.last.val + 1 ∧ B.left.val + l ≤ B.right.val + 1 ∧
  u+l ≤ B.first.val ∧ B.last.val + l + v < r ∧ l ≤ B.left.val ∧ B.right.val + l < w

def rows (B : Box r w) (l : ℕ) : Set ℕ := Set.Icc (B.first.val-l) (B.last.val+l)
def cols (B : Box r w) (l : ℕ) : Set ℕ := Set.Icc (B.left.val-l) (B.right.val+l)
def inside (B : Box r w) : Set (Cell r w) := {a | a.1.val ∈ B.rows 0 ∧ a.2.val ∈ B.cols 0}

def vertices (B : Box r w) (F : Mosaic D r w) := F.Support B.inside

def link (B : Box r w) (a d : Cell r w) :=
  a.Down d ∧ a.2.val ∈ B.cols 0 ∧ (d.1 = B.first ∨ a.1 = B.last)

def forbidden (B : Box r w) (F : Mosaic D r w) : Set V :=
  B.vertices F ∪ {v | ∃ a d, B.link a d ∧ ∃ x, F.On a d x ∧ x.1 = v}

def standard (B : Box r w) (l u k : ℕ) :=
  B.first.val = u+3*l*k+l ∧ B.last.val+1 = u+3*l*k+2*l ∧
  B.left.val = 3*l*k+l ∧ B.right.val+1 = 3*l*k+2*l

end Box

def Separated (B : Fin n → Box r w) (l u v : ℕ) :=
  (∀ i, (B i).Proper l u v) ∧ Pairwise fun i j ↦
    Disjoint ((B i).rows l) ((B j).rows l) ∧ Disjoint ((B i).cols l) ((B j).cols l)

def Crossing (f : I → Dart V) (U : Set V) (x y : State V) :=
  x.1 ∈ U ∧ Relation.ReflTransGen (fun a d ↦ (directed f).Adj a d ∧ d.1 ∈ U) x y

def Switches (F : Mosaic D r w) (pos : 0 < r) (f : I → Dart V) (U : Set V) :=
  (∃ j k, Crossing f U (F.bottom pos j) (mate (F.bottom pos k))) ∧
  (∃ j k, Crossing f U (mate (F.top pos j)) (F.top pos k))

def Usable (F : Mosaic D r w) (pos : 0 < r) (f : I → Dart V) (B : Box r w) (m : ℕ) :=
  ∀ X : Finset V, X.card ≤ m → Switches F pos f ((X : Set V) ∪ B.forbidden F)ᶜ

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
