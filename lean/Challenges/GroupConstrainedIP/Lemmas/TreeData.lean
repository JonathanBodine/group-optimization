import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.TreeEncoding
import Challenges.GroupConstrainedIP.TreeShape

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GroupSFM.Machine Polyhedra StarRefinement Assembly Signed Circuits Matrix

/-- In Theorem 5.1 each node lists its display and local elements. The array `name` gives the
original column index of each local element, with `none` for virtual elements. The array `pos`
locates each original column at the node that owns it. -/
structure SignedTree (n b k : ℕ) where
  tree : Rooted b k
  cols : Fin b → ℕ
  display : ∀ u, Display (cols u)
  name : ∀ u, Fin (cols u) → Option (Fin n)
  pos : ∀ u, Fin n → Option (Fin (cols u))
  slot : ∀ u, Fin k → Slot (cols u)

namespace SignedTree

variable {n b k : ℕ} (S : SignedTree n b k)

/-- Theorem 5.1 places copies of a marker at both ends of its edge. -/
def incident (u : Fin b) (j : Fin k) := S.tree.parent j = u ∨ S.tree.child j = u

/-- Lemma A.3 and Theorem 5.1. Each original column has a unique position.
The other positions partition into disjoint markers, paired across each tree edge. -/
structure Placement : Prop where
  owns : ∀ a, ∃! u, (S.pos u a).isSome
  inverse : ∀ u i a, S.name u i = some a ↔ S.pos u a = some i
  partition : ∀ u i, (S.name u i).isSome ↔ ∀ j, i ∉ (S.slot u j).uses
  apart : ∀ u j j', j ≠ j' → ∀ i ∈ (S.slot u j).uses, i ∉ (S.slot u j').uses
  distinct : ∀ u j, (S.slot u j).distinct
  off : ∀ u j, ¬ S.incident u j → S.slot u j = .empty
  paired : ∀ j, arity (S.slot (S.tree.parent j) j) = arity (S.slot (S.tree.child j) j)

/-- Theorem 5.1. The signed displays have the required shapes and each triple
supports the line of constant dependences over both the integers and the reals. -/
structure Valid : Prop extends S.Placement where
  shape : ∀ u, StrictShape (S.slot u) (S.display u)
  line : ∀ u j, ¬ (S.slot u j).short →
    LineOn (S.slot u j).uses (Kernel (R := ℤ) (S.display u)) ∧
    LineOn (S.slot u j).uses (Kernel (R := ℝ) (S.display u))

/-- In Theorem 5.1 local kernel vectors project to z and agree on one common trace per edge. -/
def Matched {R : Type} [CommRing R] (z : Fin n → R) : Prop :=
  ∃ q : Fin k → Fin 3 → R, ∀ u, ∃ y, Kernel (S.display u) y ∧
    (∀ a i, S.pos u a = some i → y i = z a) ∧
    ∀ j, S.incident u j → (S.slot u j).trace y = q j

/-- The output of Theorem 5.1 lists the tree, displays, two position arrays and ordered markers.
The two copies of a marker match by equality of their traces, as required by `Matched`. -/
def encode : Value :=
  .pair (.branchEnds S.tree) (.vec b fun u ↦
    .pair (.signedDisplay (S.display u))
      (.pair (.vec (S.cols u) fun i ↦ .occurrence (S.name u i))
        (.pair (.vec n fun a ↦ .occurrence (S.pos u a))
          (.vec k fun j ↦ .bagSlot (S.slot u j)))))

end SignedTree

/-- Appendix A.1. Reduction modulo two uses the same column indices. -/
abbrev Binary := ZMod 2

variable {p n b k : ℕ}

/-- Appendix A.1. The binary column span of a subset. -/
def binarySpan (A : Mat ℤ p n) (X : Finset (Fin n)) :=
  Submodule.span Binary ((A.map (Int.castRingHom Binary)).col '' X)

/-- Appendix A.1, Lemma A.1. Nonempty sides and, at a positive stage, ranks strictly larger than
the connectivity. -/
def Separation (A : Mat ℤ p n) (s : ℕ) (X : Finset (Fin n)) :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧
  Module.finrank Binary ↥(binarySpan A X ⊓ binarySpan A Xᶜ) = s ∧
  (s ≠ 0 → s < Module.finrank Binary (binarySpan A X) ∧
    s < Module.finrank Binary (binarySpan A Xᶜ))

/-- Appendix A.1, Lemma A.1. All earlier stages have been completed. -/
def CompleteBelow (A : Mat ℤ p n) (s : ℕ) := ∀ i < s, ∀ X, ¬Separation A i X

/-- Appendix A.2. The two pieces share binary marker coordinates before taking traces. -/
def marker {e : ℕ} (y : Vec Binary e) : Slot e → Fin 3 → Binary
  | .empty => 0
  | .single i => ![y i,0,0]
  | .triple f => y ∘ f

/-- Appendix A.1. A marked triangle is a minimally dependent three-element set. -/
def Triangle (A : Mat ℤ p n) (X : Finset (Fin n)) :=
  let M := A.map (Int.castRingHom Binary)
  X.card = 3 ∧ ¬LinearIndepOn Binary M.col X ∧
    ∀ Y : Finset (Fin n), Y ⊂ X → LinearIndepOn Binary M.col Y

/-- Lemma A.3. Project binary vectors agreeing on the marker coordinates of each edge. -/
def BinaryProjection (S : SignedTree n b k) (x : Vec Binary n) :=
  ∃ t : Fin k → Fin 3 → Binary, ∀ u, ∃ y, Kernel (S.display u) y ∧
    (∀ a i, S.pos u a = some i → y i = x a) ∧
    ∀ j, S.incident u j → marker y (S.slot u j) = t j

/-- Lemma A.3. Partition the coordinates as in Theorem 5.1, before imposing graph shapes.
Every pattern on one marker extends to a local dependence. -/
structure BinaryTree (S : SignedTree n b k) : Prop extends S.Placement where
  surjective : ∀ u j (v : Vec Binary (S.cols u)), ∃ y, Kernel (S.display u) y ∧
    marker y (S.slot u j) = marker v (S.slot u j)

/-- Lemmas A.2 and A.3. Append each nonzero vector of the intersection once.
The TU representation may change signs and rows but must give this binary kernel. -/
def RepresentsPiece {m r : ℕ} (A : Mat ℤ p n) (X : Finset (Fin n))
    (f : Fin m → Vec Binary p) (B : Mat ℤ r (X.card + m)) :=
  let U := binarySpan A X ⊓ binarySpan A Xᶜ
  Function.Injective f ∧ Set.range f = {u ∈ U | u ≠ 0} ∧ TotallyUnimodular B ∧
  -- The first block indexes X in increasing order. The second starts after X.card columns.
  ∀ z, B.map (Int.castRingHom Binary) *ᵥ z = 0 ↔
    (∑ i : Fin X.card, z (Fin.castAdd m i) •
      (A.map (Int.castRingHom Binary)).col (X.orderEmbOfFin rfl i)) +
      (∑ j, z (Fin.natAdd X.card j) • f j) = 0

/-- Lemma A.3. An intermediate piece represents the nodes into which it will separate.
Each column carries its final address, a node and a local column of the output tree S. -/
structure BinaryPiece (S : SignedTree n b k) where
  nodes : Finset (Fin b)
  rows : ℕ
  cols : ℕ
  mat : Mat ℤ rows cols
  addr : Fin cols → (Σ u, Fin (S.cols u))
  inside : ∀ i, (addr i).1 ∈ nodes

namespace BinaryPiece

variable {S : SignedTree n b k}

/-- Appendix A.2. The new columns occupy the marker positions in their common order. -/
def positions {e : ℕ} : Slot e → List (Fin e)
  | .empty => []
  | .single i => [i]
  | .triple g => List.ofFn g

/-- Lemma A.3. Keep the addresses on X and give the appended vectors f the positions of
edge j at endpoint u. The bijection allows local renumbering, with no extra columns. -/
def Side (P Q : BinaryPiece S) (X : Finset (Fin P.cols)) (j : Fin k) (u : Fin b)
    {m : ℕ} (f : Fin m → Vec Binary P.rows) :=
  ∃ e : Fin (X.card + m) ≃ Fin Q.cols,
    RepresentsPiece P.mat X f (Q.mat.submatrix id e) ∧
    (∀ i, Q.addr (e (Fin.castAdd m i)) = P.addr (X.orderEmbOfFin rfl i)) ∧
    List.ofFn (fun i : Fin m ↦ Q.addr (e (Fin.natAdd X.card i))) =
      (positions (S.slot u j)).map (fun a ↦ ⟨u, a⟩)

/-- Appendix A.2. At a separation only the two pieces across j replace P. The child side
is the part of P in the branch of j. An earlier marker stays together since all its
columns have the same final node. An empty marker follows its endpoint on either side.
Both new copies use the very same enumeration f of the nonzero intersection vectors. -/
def Step (s : ℕ) (before after : Multiset (BinaryPiece S)) :=
  ∃ (rest : Multiset (BinaryPiece S)) (P L R : BinaryPiece S) (j : Fin k)
    (X : Finset (Fin P.cols)) (m : ℕ) (f : Fin m → Vec Binary P.rows),
    before = P ::ₘ rest ∧ after = L ::ₘ R ::ₘ rest ∧
    CompleteBelow P.mat s ∧ Separation P.mat s X ∧
    S.tree.parent j ∈ P.nodes ∧ S.tree.child j ∈ P.nodes ∧
    L.nodes = P.nodes \ S.tree.branch j ∧ R.nodes = P.nodes ∩ S.tree.branch j ∧
    P.Side L X j (S.tree.parent j) f ∧ P.Side R Xᶜ j (S.tree.child j) f

/-- Lemma A.3. Perform zero or more separations of connectivity s until the stage is
complete on every piece, including the conditions from earlier stages. -/
def Stage (s : ℕ) (before after : Multiset (BinaryPiece S)) :=
  Relation.ReflTransGen (Step s) before after ∧ ∀ P ∈ after, CompleteBelow P.mat (s+1)

/-- Lemma A.3. Each remaining piece is one node, with exactly its displayed matrix
after putting the columns in the output order. -/
def Final (P : BinaryPiece S) :=
  ∃ (u : Fin b) (e : Fin (S.cols u) ≃ Fin P.cols), P.nodes = {u} ∧
    (∀ i, P.addr (e i) = ⟨u, i⟩) ∧ S.display u = .matrix P.rows (P.mat.submatrix id e)

end BinaryPiece

/-- Lemma A.3. Start with A alone and its original column names. The three stages
successively separate at connectivity zero, one and two. The intermediate pieces
witness how S arises and are not extra output of the machine. -/
def ThreeStages (A : Mat ℤ p n) (S : SignedTree n b k) :=
  ∃ addr : Fin n → (Σ u, Fin (S.cols u)),
    (∀ i, S.name (addr i).1 (addr i).2 = some i) ∧
    let start : BinaryPiece S := ⟨Finset.univ, p, n, A, addr, fun _ ↦ Finset.mem_univ _⟩
    ∃ F G H, BinaryPiece.Stage 0 {start} F ∧ BinaryPiece.Stage 1 F G ∧
      BinaryPiece.Stage 2 G H ∧ ∀ P ∈ H, P.Final

end GroupOptimization.GroupConstrainedIP
