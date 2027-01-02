module

public import Challenges.DeltaModularIP.Shared.Disks

/-!
# Working squares, the reserved graph and Case B in the proof of Theorem 8.16
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Deep

open scoped Classical

variable {α β ι : Type}

/-- Theorem 8.16, claims (a) and (b). The common side s of the two squares in the t by t model. -/
def workingSide (t : ℤ) : ℤ := (t - 6) / 2

/-- Theorem 8.16, claims (a) and (b). Choose the working region w and the reserved square x.
The vertices of the projected perimeter are exactly the nodes on C. By (D1) their side
determines the side of the whole projected perimeter. -/
structure WorkingSquares (R : RuralCompass α β ι) where
  t : ℤ
  height : t = ((R.H.h : ℤ) - 20) / 40
  large : 10 ≤ t
  M : GridModel R t
  D : Drawing R.nodeGraph
  polygonal : D.Polygonal
  w : Square
  x : Square
  choice :
    let s := workingSide t
    let first : Square := ⟨2, 2, s⟩
    let second : Square := ⟨4 + s, 2, s⟩
    (w = first ∧ x = second) ∨ (w = second ∧ x = first)
  perimeter : R.H.C ∩ R.nodes ⊆ nodesIn D (M.disk D w)ᶜ

variable {R : RuralCompass α β ι}

/-- Theorem 8.16, claims (a) and (b). A working square lies in the lattice interior of w. -/
def WorkingSquares.Working (W : WorkingSquares R) (S : Square) : Prop :=
  S.Valid W.t ∧ S.points ⊆ (W.w.expand (-1)).points

/-- Theorem 8.16, claim (b). The subgraph Xₓ consists of the X_q in x and the chosen
joining edges with both indices in x. Their ends already belong to the X_q. -/
def WorkingSquares.reserved (W : WorkingSquares R) : Graph α β :=
  let vertices := ⋃ q : Index W.t, ⋃ _ : q.val ∈ W.x.points, (W.M.X q).vertexSet
  let edges := ⋃ q : Index W.t, ⋃ _ : q.val ∈ W.x.points, (W.M.X q).edgeSet
  let links := {l : GridLink W.t | l.q.val ∈ W.x.points ∧ l.q'.val ∈ W.x.points}
  (R.K.restrict (edges ∪ W.M.e '' links)).induce vertices

/-- Theorem 8.16, claim (b). A witness flap shares a node with a reserved tree outside
the disk of w and has no node in the interior of that disk. -/
def WorkingSquares.ReservedFlap (W : WorkingSquares R) (A : ι) : Prop :=
  let disk := W.M.disk W.D W.w
  (∃ q : Index W.t, q.val ∈ W.x.points ∧ (R.nd A ∩ (W.M.Y q).vertexSet).Nonempty ∧
    (W.M.Y q).vertexSet ⊆ nodesIn W.D diskᶜ) ∧
  Disjoint (R.nd A) (nodesIn W.D (interior disk))

/-- Theorem 8.16, claims (c) and (d). In Case B, s₀ ≤ τ − 1. Equivalently, the disk of every
working square of side at least τ contains a node of a flap with an end of an apex edge.
Take the largest n allowed by the layout. -/
structure CaseB (W : WorkingSquares R) where
  τ : ℕ
  side : 2 ≤ τ
  near : ∀ S, W.Working S → (τ : ℤ) ≤ S.s →
    ∃ A, (R.nd A ∩ nodesIn W.D (W.M.disk W.D S)).Nonempty ∧
      ∃ e, (R.apexEnd e).val ∈ (R.flap A).vertexSet
  n : ℕ
  positive : 1 ≤ n
  largest : IsGreatest {m : ℕ | (m : ℤ) * (τ + 30) + 14 ≤ W.w.s} n

variable {W : WorkingSquares R}

/-- Theorem 8.16, claims (c) and (d). In Case B, S₀ starts twelve units before the first tile
in each coordinate. The square S_k expands S₀ by 3k on each side. -/
def CaseB.square (B : CaseB W) (k : ℕ) : Square :=
  let i₁ := W.w.i + 9 * B.n + 13
  let j₁ := W.w.j + 9 * B.n + 13
  let S₀ : Square := ⟨i₁ - 12, j₁ - 12, 12 + (B.n : ℤ) * (B.τ + 12)⟩
  S₀.expand (3 * (k : ℤ))

/-- Theorem 8.16, claims (c) and (d). Each edge of Q(S) names its flap in its first component. -/
def GridModel.fenceFlaps {t : ℤ} (M : GridModel R t) (S : Square) : Set ι :=
  Prod.fst '' (M.Q S).edgeSet

/-- Theorem 8.16, claims (c) and (d). All vertices of the flaps forming the kth fence. -/
def CaseB.fenceVertices (B : CaseB W) (k : Fin (3 * B.n)) : Set α :=
  ⋃ A ∈ W.M.fenceFlaps (B.square k.val), (R.flap A).vertexSet

/-- Theorem 8.16, claim (c). The inner family consists of the flaps of the zeroth fence
and all flaps with a node strictly inside the disk of S₀. -/
def CaseB.innerFlaps (B : CaseB W) : Set ι :=
  W.M.fenceFlaps (B.square 0) ∪
    {A | (R.nd A ∩ nodesIn W.D (interior (W.M.disk W.D (B.square 0)))).Nonempty}

end GroupOptimization.DeltaModularIP.Deep
