import GeneralDeltaChallenges.AstraHostConfig

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-! # Lemma F.7. Drawing the final host

The arcs are indexed by the columns of H. The image of a column
is positive at the tail, negative at the head. Simple with three
vertices in the union of the endpoints is exactly a triangle.
The input requires only the host and the anchors. -/

open Polyhedra

variable {m d v n : ℕ}

def place (p : Fin m → Fin v) : Mat ℤ v m :=
  (1 : Mat ℤ v v).submatrix id p

def ends (G : Digraph v n) (i : Fin n) : Finset (Fin v) := {G.tail i,G.head i}

structure Network (B : Board m) where
  G : Digraph (B.d+1) B.n
  U : Mat ℤ (B.d+1) B.d
  p : Fin (m+1) → Fin (B.d+1)

namespace Network

variable {B : Board m} (N : Network B)

def code := Value.pair (numbers N.G.tail)
  (.pair (numbers N.G.head) (.pair (tab N.U) (numbers N.p)))

structure Valid : Prop where
  connected : N.G.Connected
  loopless : ∀ i, N.G.tail i ≠ N.G.head i
  simple : Function.Injective (ends N.G)
  injective : Function.Injective (overQ N.U).mulVec
  arcs : ∀ i, N.U *ᵥ B.H.col i = Pi.single (N.G.tail i) 1 - Pi.single (N.G.head i) 1
  pins : Function.Injective N.p
  root : ∀ i, N.U *ᵥ B.W.col i = Pi.single (N.p i) 1 - Pi.single (N.p 0) 1
  action : ∀ ξ : Fin (m+1) → ℚ, ∑ i, ξ i = 0 →
    overQ N.U *ᵥ overQ B.W *ᵥ ξ = overQ (place N.p) *ᵥ ξ
  triangle : ∀ i j k, Triple B.H i j k →
    (ends N.G i ∪ ends N.G j ∪ ends N.G k).card = 3

end Network

structure Final where
  m : ℕ
  B : Board m
  none : Earlier (overQ B.H) 3

def Final.src (i : Final) := Value.pair (.pair (.idx 1) (.rat 1)) i.B.code

def Draw : Prop :=
  BitRun Final.src fun i y ↦ ∃ N : Network i.B, N.Valid ∧ y = N.code

end GroupOptimization.GeneralDeltaIP.Astra.Host
