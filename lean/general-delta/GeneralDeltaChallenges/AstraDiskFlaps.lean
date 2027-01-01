import GeneralDeltaChallenges.Paper3WallRural

/-! # Flaps, nodes, projections and hulls (Appendix D) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set WallGraph Binary Relations Interior Paper.S3

variable {E V : Type}

def piece (H : Set E) (t : E → Set V) (A : Set V) := H ∩ t ⁻¹' {A}

def nodes (H : Set E) (t : E → Set V) : Set V := ⋃ A ∈ t '' H, A

/-- Only these clauses of the division are needed. In particular these facts
apply with arbitrarily many nodes per flap. The vertex set is given by the
endpoints, as for Paper III's edge-labelled divisions. -/
structure Divides (a b : E → V) (H : Set E) (C : Set V) (t : E → Set V) : Prop where
  corners : C.Nonempty
  included : C ⊆ vertices a b H
  connected : Tied a b H (vertices a b H)
  border : ∀ A ∈ t '' H, Flap.boundary a b H C (piece H t A) = A
  links : ∀ A ∈ t '' H, Flap.Internal a b (piece H t A) A

def incident (a b : E → V) (e : E) (x : V) := a e = x ∨ b e = x

/-- Edge-labelled segment from position i to j, including cyclic segments
after cutting the cycle at i. -/
def segment (a b : E → V) (H : Set E) (p : ℕ → V) (e : ℕ → E) (i j : ℕ) :=
  ∀ k, i ≤ k → k < j → e k ∈ H ∧ join a b (e k) (p k) (p (k+1))

/-- D.18. The prefix ends at any j with no node strictly before j.
Taking j at the end also covers a path without nodes. -/
def FlapsAndNodes : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {C : Set V} {t : E → Set V},
    Divides a b H C t →
    (∀ x ∈ vertices a b H \ nodes H t, ∃! A, A ∈ t '' H ∧
      x ∈ vertices a b (piece H t A) ∧ ∀ e ∈ H, incident a b e x → t e = A) ∧
    (∀ A ∈ t '' H, vertices a b (piece H t A) ∩ nodes H t = A) ∧
    (∀ A ∈ t '' H, ∀ p e j, p 0 ∈ vertices a b (piece H t A) → segment a b H p e 0 j →
      (∀ i < j, p i ∉ nodes H t) →
      (∀ i < j, e i ∈ piece H t A) ∧ (∀ i ≤ j, p i ∈ vertices a b (piece H t A)) ∧
        (p j ∈ nodes H t → p j ∈ A)) ∧
    C ⊆ nodes H t ∧
    ∀ A ∈ t '' H, A.Nonempty ∧ Tied a b (piece H t A) (vertices a b (piece H t A))

/-- A distinct pair contributes an edge labelled by A. Existentially
forgetting A suffices for adjacency and does not identify parallel edges in
the statement concerning each consecutive pair. -/
def belongs (H : Set E) (t : E → Set V) (A : Set V) (u v : V) :=
  A ∈ t '' H ∧ u ∈ A ∧ v ∈ A ∧ u ≠ v

def neighboring (H : Set E) (t : E → Set V) (u v : V) := ∃ A, belongs H t A u v

def nodeConnected (H : Set E) (t : E → Set V) (N : Set V) :=
  ∀ f : Bits V, (∀ u ∈ N, ∀ v ∈ N, neighboring H t u v → f u = f v) →
    ∀ u ∈ N, ∀ v ∈ N, f u = f v

def hullEdges (H : Set E) (t : E → Set V) (N : Set V) := {e ∈ H | (t e ∩ N).Nonempty}

def closeNodes (H : Set E) (t : E → Set V) (x y : V) := x = y ∨ neighboring H t x y

/-- D.19. Projection in path order is stated on every consecutive pair of
node positions. The final implication uses the equivalent contrapositive. -/
def ProjectionsAndHulls : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {C : Set V} {t : E → Set V},
    Divides a b H C t →
    (∀ p e i j, i < j → segment a b H p e i j →
      p i ∈ nodes H t → p j ∈ nodes H t → p i ≠ p j →
      (∀ k, i < k → k < j → p k ∉ nodes H t) →
      ∃ A, belongs H t A (p i) (p j) ∧ (∀ k, i ≤ k → k < j → e k ∈ piece H t A) ∧
        (∀ k, i ≤ k → k ≤ j → p k ∈ vertices a b (piece H t A))) ∧
    nodeConnected H t (nodes H t) ∧
    (∀ X ⊆ vertices a b H, Tied a b H X → (X ∩ nodes H t).Nonempty →
      nodeConnected H t (X ∩ nodes H t) ∧
      (∀ Y ⊆ vertices a b H, Tied a b H Y → (Y ∩ nodes H t).Nonempty →
        Disjoint X Y → ∀ x ∈ X, ∀ y ∈ Y, Adj a b H x y →
        ∃ u ∈ X ∩ nodes H t, ∃ v ∈ Y ∩ nodes H t, neighboring H t u v) ∧
      X ⊆ vertices a b (hullEdges H t (X ∩ nodes H t)) ∧
      (∀ e ∈ H, ∀ x ∈ X, incident a b e x → e ∈ hullEdges H t (X ∩ nodes H t))) ∧
    (∀ N M, (vertices a b (hullEdges H t N) ∩ vertices a b (hullEdges H t M)).Nonempty →
      ∃ x ∈ N, ∃ y ∈ M, ∃ z, closeNodes H t x z ∧ closeNodes H t z y)


def onSide (a b : E → V) (H : Set E) (t : E → Set V) (I : Set V) (x : V) :=
  (x ∈ nodes H t ∧ x ∈ I) ∨ (x ∉ nodes H t ∧
    ∃ A ∈ t '' H, x ∈ vertices a b (piece H t A) ∧ (A ∩ I).Nonempty)

/-- D.24 for any separator of the node graph. I and D are the inverse
images of the open and closed disks. The no-straddling hypothesis is
exactly the first conclusion of D.23(3). -/
def CompassSeparation : Prop :=
  ∀ {E V : Type} {a b : E → V} {H : Set E} {C : Set V} {t : E → Set V},
    Divides a b H C t → ∀ I D : Set V, I ⊆ D →
    (∀ A ∈ t '' H, (A ∩ I).Nonempty → A ⊆ D) →
    ∀ P, Tied a b H P → ∀ x ∈ P, onSide a b H t I x →
    ∀ y ∈ P, onSide a b H t Dᶜ y → (P ∩ nodes H t ∩ (D \ I)).Nonempty

end GroupOptimization.GeneralDeltaIP.Astra.Disk
