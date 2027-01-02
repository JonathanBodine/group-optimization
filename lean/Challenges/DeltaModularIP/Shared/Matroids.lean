module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Regularity
public import Challenges.DeltaModularIP.Shared.SumTrees

/-!
# Column matroids, separators, signed trees and graphic spaces
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.SignedSumTrees

open Matrix GroupSFM.Machine
open scoped Classical

variable {E I : Type} {n k : ℕ}

/-! ## B.8. Column matroids, separators and signed factorization -/

/-- B.8, conventions. The independent sets of M are the independent column sets on M.E. -/
def Represents {K : Type} [Field K] (A : Matrix I E K) (M : Matroid E) : Prop :=
  ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn K A.col X

/-- Lemma B.17 (Signed factorization). The column matroid on all the labels of the
integral matrix A. -/
def ColumnMatroid (A : Matrix I E ℤ) (M : Matroid E) : Prop :=
  M.E = Set.univ ∧ Represents (overQ A) M

/-- B.8, conventions. Rank on a finite set of labels. -/
def r (M : Matroid E) (X : Set E) : ℕ := (M.eRk X).toNat

/-- B.8, conventions. Connectivity of the partition with first shore X. -/
def connectivity (M : Matroid E) (X : Set E) : ℕ :=
  r M X + r M (M.E \ X) - r M M.E

/-- B.8, conventions and Lemma B.20 (A rank witness). Exclude separations of order below k, where
a j-separation has at least j elements on each side and connectivity less than j. -/
def KConnected (k : ℕ) (M : Matroid E) : Prop :=
  ∀ j < k, ∀ X : Set E, ¬ (X ⊆ M.E ∧ j ≤ X.ncard ∧ j ≤ (M.E \ X).ncard ∧
    connectivity M X < j)

/-- Lemma B.19 (Star refinement) and Lemma B.20 (A rank witness). Three-connectivity includes the
four-element minimum of §6.5. -/
def ThreeConnectedMatroid (M : Matroid E) : Prop := 4 ≤ M.E.ncard ∧ KConnected 3 M

/-- B.8, conventions. A connected matroid has no nontrivial cut of connectivity zero. -/
def Connected (M : Matroid E) : Prop := KConnected 2 M

/-- Lemma B.17(1) (Signed factorization). Both ranks are at least two at this cut of
connectivity one. -/
def RankOneCut (M : Matroid E) (X : Set E) : Prop :=
  X ⊆ M.E ∧ connectivity M X = 1 ∧ 2 ≤ r M X ∧ 2 ≤ r M (M.E \ X)

/-- B.8, conventions. Reducedness excludes even cuts that split a separator. -/
def Reduced (M : Matroid E) : Prop := Connected M ∧ ∀ X, ¬ RankOneCut M X

/-- Lemma B.17 (Signed factorization). The old separators are disjoint singletons and
three-element circuits. Only their sets matter to the cut hypotheses. -/
def Separators (M : Matroid E) (𝒟 : Set (Set E)) : Prop :=
  𝒟.PairwiseDisjoint id ∧
    ∀ D ∈ 𝒟, D ⊆ M.E ∧ (D.ncard = 1 ∨ (D.ncard = 3 ∧ M.IsCircuit D))

/-- B.8, conventions. Every separator triangle is wholly on one shore. -/
def Unsplit (𝒟 : Set (Set E)) (X : Set E) : Prop :=
  ∀ D ∈ 𝒟, D.ncard = 3 → D ⊆ X ∨ Disjoint D X

/-- Lemma B.17(2) (Signed factorization). The exclusion at connectivity one concerns only unsplit
cuts. The given cut has connectivity two, side sizes at least four and ranks at least three. -/
def RankTwoCut (M : Matroid E) (𝒟 : Set (Set E)) (X : Set E) : Prop :=
  Connected M ∧ (∀ W, RankOneCut M W → ¬ Unsplit 𝒟 W) ∧ X ⊆ M.E ∧
    Unsplit 𝒟 X ∧ connectivity M X = 2 ∧ 4 ≤ X.ncard ∧ 4 ≤ (M.E \ X).ncard ∧
    3 ≤ r M X ∧ 3 ≤ r M (M.E \ X)

/-- Corollary 6.5 (Sides of a sum tree) and Lemmas B.17 (Signed factorization),
B.18 (Proper sums and unsplitting) and B.19 (Star refinement). The empty, singleton and triangle
cases of the separator condition at one end. The last condition rules out every cocircuit in D. -/
def SeparatorEnd (M : Matroid E) (D : Set E) : Prop :=
  D = ∅ ∨ (∃ f, D = {f} ∧ f ∈ M.E ∧ ¬ M.IsLoop f ∧ ¬ M.IsColoop f) ∨
    (D.ncard = 3 ∧ M.IsCircuit D ∧ ∀ C ⊆ D, ¬ M.IsCocircuit C)

/-- Lemma B.17 (Signed factorization). A TU matrix of full row rank, hence with
entries zero or ±1. -/
def FullTU (A : Matrix (Fin k) E ℤ) : Prop := TU A ∧ LinearIndependent ℚ (overQ A).row

/-! ## B.8. Proper sums and unsplitting -/

/-- Lemma B.18 (Proper sums and unsplitting). A binary matroid is represented over the
two-element field. -/
def BinaryMatroid (M : Matroid E) : Prop :=
  ∃ (m : ℕ) (A : Matrix (Fin m) E (ZMod 2)), Represents A M

/-- Section 6 and Lemma B.18 (Proper sums and unsplitting). A binary cycle is a disjoint
union of circuits. -/
def Cycle (M : Matroid E) (C : Set E) : Prop :=
  ∃ P : Finset (Set E), (∀ D ∈ P, M.IsCircuit D) ∧
    (P : Set (Set E)).PairwiseDisjoint id ∧ C = ⋃ D ∈ P, D

/-- Lemma B.18(1) (Proper sums and unsplitting). Identify the two copies of S by label. The two
bags need only the separator conditions of Corollary 6.5 (Sides of a sum tree). There is no lower
bound on shore sizes. -/
def TwoBags (M MX MY : Matroid E) : Prop :=
  let S := MX.E ∩ MY.E
  BinaryMatroid M ∧ BinaryMatroid MX ∧ BinaryMatroid MY ∧
    SeparatorEnd MX S ∧ SeparatorEnd MY S ∧ M.E = (MX.E \ S) ∪ (MY.E \ S) ∧
    ∀ C, Cycle M C ↔ ∃ U V, Cycle MX U ∧ Cycle MY V ∧ U ∩ S = V ∩ S ∧ C = (U ∪ V) \ S

/-- Lemma B.18(2) (Proper sums and unsplitting). Keep the unmarked elements of X and place
each disjoint triangle on its majority side. This moves exactly the singleton of each
split triangle. -/
def unsplitShore (𝒟 : Set (Set E)) (X : Set E) : Set E :=
  (X \ ⋃₀ 𝒟) ∪ ⋃₀ {D ∈ 𝒟 | 2 ≤ (X ∩ D).ncard}

/-! ## B.8. Signed trees and the refinement of cographic bags -/

/-- Lemma B.19 (Star refinement) and Lemma B.20 (A rank witness). Standard binary representation of
R₁₀, the identity followed by the five
cyclic triples of consecutive coordinates in the proof of B.20. -/
def R₁₀ : Matrix (Fin 5) (Fin 10) (ZMod 2) :=
  let D : Matrix (Fin 5) (Fin 5) ℤ :=
    !![ 1, -1,  0,  0, -1;
       -1,  1, -1,  0,  0;
        0, -1,  1, -1,  0;
        0,  0, -1,  1, -1;
       -1,  0,  0, -1,  1]
  let A : Matrix (Fin 5) (Fin (5 + 5)) ℤ :=
    fun i ↦ Fin.addCases ((1 : Matrix (Fin 5) (Fin 5) ℤ) i) (D i)
  A.map (fun z ↦ (z : ZMod 2))

/-- The three bag types of Theorem 6.4 (Signed sum trees) used in Lemma B.19 (Star refinement). The
last map names each parallel class by
its column of R₁₀. -/
inductive Kind (m : ℕ) where
  | graphic (v : ℕ) (G : Polyhedra.Digraph v m)
  | cographic (v : ℕ) (H : Polyhedra.Digraph v m)
  | sporadic (cls : Fin m → Fin 10)

/-- Lemma B.19 (Star refinement). A bag stores its TU matrix as well as its graph or R₁₀ display.
The product of the two local signs of a virtual label is its identification sign. -/
structure Bag where
  id : ℕ
  cols : ℕ
  rows : ℕ
  A : Matrix (Fin rows) (Fin cols) ℤ
  kind : Kind cols
  label : Fin cols → ℕ
  neg : Fin cols → Bool

/-- Lemma B.19 (Star refinement). A tree edge lists the common labels in separator order. The edge
ID also distinguishes empty separators. -/
structure Link where
  id : ℕ
  left : ℕ
  right : ℕ
  keys : List ℕ

/-- Lemma B.19 (Star refinement). The list order fixes the input and output numbering. -/
structure SignedTree where
  bags : List Bag
  links : List Link

/-- Lemma B.19 (Star refinement). The set of labels in a bag. -/
def Bag.labels (b : Bag) : Set ℕ := Set.range b.label

/-- Lemma B.19 (Star refinement). The separator D of a link. -/
def Link.D (l : Link) : Set ℕ := {a | a ∈ l.keys}

/-- Lemma B.19 (Star refinement). An end of the link is the indicated bag. -/
def Link.atBag (l : Link) (b : Bag) : Prop := l.left = b.id ∨ l.right = b.id

/-- Lemma B.19 (Star refinement). Reachability by links in either direction. -/
def joined (links : List Link) : ℕ → ℕ → Prop :=
  Relation.EqvGen (fun i j ↦ ∃ l ∈ links, l.left = i ∧ l.right = j)

/-- Lemma B.19 (Star refinement). A nonempty connected tree, with every edge a bridge. Labels
below n are real. The other labels occur just at both ends of their unique separator. -/
def SignedTree.Labelled (S : SignedTree) (n : ℕ) : Prop :=
  let ids := S.bags.map Bag.id
  ids ≠ [] ∧ ids.Nodup ∧ (S.links.map Link.id).Nodup ∧
  (∀ i ∈ ids, ∀ j ∈ ids, joined S.links i j) ∧
  (∀ l ∈ S.links, l.left ∈ ids ∧ l.right ∈ ids ∧
    ¬ joined (S.links.filter fun k ↦ k.id != l.id) l.left l.right) ∧
  (∀ b ∈ S.bags, Function.Injective b.label ∧ ∀ i, b.label i < n → b.neg i = false) ∧
  (∀ a : Fin n, ∃! b, b ∈ S.bags ∧ a.val ∈ b.labels) ∧
  (S.links.flatMap Link.keys).Nodup ∧ (∀ l ∈ S.links, ∀ a ∈ l.D, n ≤ a) ∧
  ∀ b ∈ S.bags, ∀ a, n ≤ a → (a ∈ b.labels ↔ ∃ l ∈ S.links, l.atBag b ∧ a ∈ l.D)

/-- Lemma B.19 (Star refinement). The common coordinates x are read with local signs over ℤ.
Modulo two this is ordinary matching of cycle coordinates. -/
def Bag.Allows {R : Type} [CommRing R] (b : Bag) (x : ℕ → R) : Prop :=
  b.A.map (Int.castRingHom R) *ᵥ (fun i ↦ if b.neg i then -x (b.label i) else x (b.label i)) = 0

/-- Lemma B.19 (Star refinement). Eliminate the virtual coordinates of a matched family. -/
def SignedTree.Matched {R : Type} [CommRing R] (S : SignedTree) (z : Fin n → R) : Prop :=
  ∃ x : ℕ → R, (∀ i : Fin n, x i.val = z i) ∧ ∀ b ∈ S.bags, b.Allows x

/-- Lemma B.19 (Star refinement). Representation of M(T) by binary cycles and exact
recovery of kerℤ T. -/
def SignedTree.RepresentsT (S : SignedTree) (T : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  (∃ M, ColumnMatroid T M ∧ ∀ C, Cycle M C ↔
    S.Matched (C.indicator (fun _ ↦ (1 : ZMod 2)))) ∧
  ∀ z, T *ᵥ z = 0 ↔ S.Matched z

/-- Lemma B.19 (Star refinement). Number of real elements in the component at i
after removing l. -/
def SignedTree.shoreSize (S : SignedTree) (n : ℕ) (l : Link) (i : ℕ) : ℕ :=
  {a : Fin n | ∃ b ∈ S.bags, a.val ∈ b.labels ∧
    joined (S.links.filter fun j ↦ j.id != l.id) i b.id}.ncard

/-- Lemma B.19 (Star refinement). The local proper-sum condition includes the extra
bag-size hypothesis. -/
def ProperAt (b : Bag) (M : Matroid (Fin b.cols)) (l : Link) : Prop :=
  SeparatorEnd M (b.label ⁻¹' l.D) ∧ 2 * l.keys.length + 1 ≤ b.cols

/-- Lemma B.19 (Star refinement). Keep one member of every nonloop parallel class. The resulting
simplification must be three-connected with at least four elements. -/
def GoodSimplification (M : Matroid E) : Prop :=
  ∃ J ⊆ M.E, (∀ j ∈ J, ¬ M.IsLoop j) ∧
    (∀ i ∈ M.E, ¬ M.IsLoop i → ∃! j, j ∈ J ∧ (i = j ∨ M.IsCircuit {i, j})) ∧
    ThreeConnectedMatroid (M.restrict J)

/-- Theorem 6.4(2) in Lemma B.19 (Star refinement). The whole degree-three star is
directed in or out. -/
abbrev Star {v m : ℕ} (H : Polyhedra.Digraph v m) (D : Set (Fin m)) : Prop :=
  DirectedStar H D

/-- Lemma B.19 (Star refinement). A virtual triangle at b. -/
def VirtualTriangle (S : SignedTree) (b : Bag) (l : Link) : Prop :=
  l ∈ S.links ∧ l.atBag b ∧ l.keys.length = 3

/-- Lemma B.19 (Star refinement) and Theorem 6.4(1) (Signed sum trees). The integer kernel
consists of the circulations of the supplied loopless digraph, including at a new middle bag. -/
def DirectedGraphic {v : ℕ} (b : Bag) (G : Polyhedra.Digraph v b.cols) : Prop :=
  G.Loopless ∧ BagModel.Circulations b.A G

/-- Lemma B.19 (Star refinement) and Theorem 6.4(2) (Signed sum trees). The integer kernel
consists of the tensions of the supplied connected loopless digraph. -/
def DirectedCographic {v : ℕ} (b : Bag) (H : Polyhedra.Digraph v b.cols) : Prop :=
  H.Connected ∧ H.Loopless ∧ BagModel.Tensions b.A H

/-- Lemma B.19 (Star refinement). In the input the cographic triangles need only carry the
all-positive signed circuit. In the refined tree they must also be stars. -/
def BagKind (S : SignedTree) (b : Bag) (M : Matroid (Fin b.cols)) (stars : Bool) : Prop :=
  match b.kind with
  | .graphic _ G =>
    DirectedGraphic b G ∧
    ∀ l, VirtualTriangle S b l → StarRefinement.DirectedTriangle G (b.label ⁻¹' l.D)
  | .cographic _ H =>
    DirectedCographic b H ∧
    ∀ l, VirtualTriangle S b l → GoodSimplification M ∧
      b.A *ᵥ (b.label ⁻¹' l.D).indicator (fun _ ↦ (1 : ℤ)) = 0 ∧
      (stars = true → Star H (b.label ⁻¹' l.D))
  | .sporadic cls =>
    Function.Surjective cls ∧ Represents (R₁₀.submatrix id cls) M ∧
    ∀ l ∈ S.links, l.atBag b → l.keys.length ≤ 1

/-- Lemma B.19 (Star refinement). Proper sums, disjoint separators, TU matrices, the three kinds,
and the local size and simplification requirements. -/
def SignedTree.Valid (S : SignedTree) (n : ℕ) (stars : Bool) : Prop :=
  S.Labelled n ∧
  (∀ l ∈ S.links, l.keys.length + 1 ≤ S.shoreSize n l l.left ∧
    l.keys.length + 1 ≤ S.shoreSize n l l.right) ∧
  ∀ b ∈ S.bags, TU b.A ∧ ∃ M, ColumnMatroid b.A M ∧ BagKind S b M stars ∧
    ∀ l ∈ S.links, l.atBag b → ProperAt b M l

/-! ## B.8. The exceptional cases in the rank witness -/

/-- Lemma B.20 (A rank witness). Simplicity excludes loops and parallel pairs. -/
def Simple (M : Matroid E) : Prop := ∀ D ⊆ M.E, D.ncard ≤ 2 → M.Indep D

/-- Lemma B.20 (A rank witness). A regular matroid admits a TU representation
over the rationals. -/
def RegularMatroid (M : Matroid E) : Prop :=
  ∃ (k : ℕ) (A : Matrix (Fin k) E ℤ), TU A ∧ Represents (overQ A) M

/-- Lemma B.20 (A rank witness). Relabel the cycle matroid of a finite multigraph by its ground
elements. Apply this to the dual to express cographicity. -/
def Graphic (M : Matroid E) : Prop :=
  ∃ (v e : ℕ) (G : Polyhedra.Digraph v e) (N : Matroid (Fin e)) (label : Fin e ↪ E),
    (N.E = Set.univ ∧ Represents (G.incidence.map (fun z ↦ (z : ZMod 2))) N) ∧
      N.mapEmbedding label = M

/-- Lemma B.20 (A rank witness). A relabelling of the standard ten columns of R₁₀. -/
def IsR₁₀ (M : Matroid E) : Prop :=
  ∃ (R : Matroid (Fin 10)) (label : Fin 10 ↪ E),
    (R.E = Set.univ ∧ Represents R₁₀ R) ∧ R.mapEmbedding label = M

/-! ## B.9. Cut spaces, trees and graphic approximation -/

/-- B.9, graphs. The image of vertex potentials under head minus tail is the binary row space of
the incidence matrix. Loops give zero columns. -/
def cutSpace {V : Type} (a c : E → V) : BinarySpace E :=
  LinearMap.range (LinearMap.pi fun i ↦
    (LinearMap.proj (c i) : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) - LinearMap.proj (a i))

/-- B.9, graphs. A space is graphic if it is the cut space of some finite graph on E. -/
def GraphicSpace (V : BinarySpace E) : Prop :=
  ∃ (m : ℕ) (a c : E → Fin m), V = cutSpace a c

end GroupOptimization.DeltaModularIP.SignedSumTrees
