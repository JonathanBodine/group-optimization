import GeneralDeltaChallenges.Paper2TUStars
import GroupOptimization.Statements.LaminarTrees

/-! # Theorem 2.12, the signed laminar tree and the coupled kernels

The output is the explicit tree format of Paper I. Its links name the
three matched slots in order and signs convert between local and shared
coordinates. `Opposition` below spells out that a single orientation
choice per link suffices to make the readings of the two ends opposite.
The integer witness permits a separate constant shift on each triangle.

For the coupled system we keep all three coordinates, taking a single
representative of the shared trace. Restricting to any collection of
bags keeps exactly its labels. For a rooted subtree this includes every
internal separator and its one parent separator.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Matrix Polyhedra StarRefinement LaminarTrees
open scoped Classical

namespace Assembly

variable (o : Output)

abbrev Index := Fin o.tree.bags.length

def bag (i : Index o) := o.tree.bags.get i

def data (i : Index o) : Block (bag o i).edges :=
  block (bag o i).rep (o.extra i)

def keys (i : Index o) (l : Link) := (bag o i).label ⁻¹' l.labels

def reading {R : Type} [Neg R] (i : Index o) (x : ℕ → R) (a : Fin (bag o i).edges) :=
  signed ((bag o i).neg a) (x ((bag o i).label a))

/-- Each slot uses the same common orientation at the two ends, up to a
single sign per separator. Multiplying the second local trace by that sign
makes singleton readings add to zero and triple readings add to zero
before the optional constant shifts. -/
def Opposition : Prop :=
  ∀ l ∈ o.tree.links, ∀ i j : Index o, (bag o i).id = l.left → (bag o j).id = l.right →
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ (x : ℕ → ℤ) a b,
      a ∈ keys o i l → (bag o i).label a = (bag o j).label b →
      reading o i x a + e * reading o j x b = 0

def triples (i : Index o) : Finset Link :=
  o.tree.links.toFinset.filter fun l ↦ l.incident (bag o i).id ∧ l.keys.length = 3

def offset (i : Index o) (c : Link → ℤ) :=
  ∑ l ∈ triples o i, (keys o i l).indicator (fun _ ↦ c l)

/-- Gluing via shared signed slots and arbitrary multiples of the
all-ones circuit on each incident triangle. -/
def Exact {r n : ℕ} (A : Mat ℤ r n) : Prop :=
  ∀ z : Fin n → ℤ, A *ᵥ z = 0 ↔ ∃ x : ℕ → ℤ,
    (∀ a, x a.val = z a) ∧ ∀ i : Index o, ∃ c : Link → ℤ,
      (data o i).matrix *ᵥ (reading o i x + offset o i c) = 0

/-- Explicit TU matrices and basic displays, proper interfaces, exact
binary and integer recovery, and the two final size bounds. -/
def Presents {r n : ℕ} (A : Mat ℤ r n) : Prop :=
  o.tree.bags.length ≤ 10 * n ∧ o.tree.occurrences ≤ 61 * n ∧
  (∃ M, SignedSums.RepresentsAll A M ∧ o.tree.decomposes A M) ∧
  (∀ i : Index o, BagSpec o.tree (bag o i) (o.extra i)) ∧
  SeparatedCenters o.tree ∧ Opposition o ∧ Exact o A

/-- Keep the physical and virtual labels of the chosen bags, without
duplicating shared slots or dropping any coordinates of triples. -/
def labels (s : Finset (Index o)) : Finset ℕ :=
  s.biUnion fun i ↦ Finset.univ.image (bag o i).label

abbrev Rows (s : Finset (Index o)) := Σ i : ↥s, Fin (data o i.val).rows

def entry (i : Index o) (r : Fin (data o i).rows) (a : ℕ) :=
  ∑ k, if (bag o i).label k = a then signed ((bag o i).neg k) ((data o i).matrix r k) else 0

def stack (s : Finset (Index o)) : Matrix (Rows o s) ↥(labels o s) ℤ :=
  Matrix.of fun r a ↦ entry o r.1.val r.2 a.val

def column (s : Finset (Index o)) (i : ↥s) (k : Fin (bag o i.val).edges) :
    ↥(labels o s) :=
  ⟨(bag o i.val).label k, Finset.mem_biUnion.mpr
    ⟨i.val,i.property,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩⟩

def Coupled (s : Finset (Index o)) (R : Type) [CommRing R] : Prop :=
  ∀ x : ↥(labels o s) → R,
    (stack o s).map (Int.castRingHom R) *ᵥ x = 0 ↔
      ∀ i : ↥s, (data o i.val).matrix.map (Int.castRingHom R) *ᵥ
        (fun k ↦ signed ((bag o i.val).neg k) (x (column o s i k))) = 0

def AllKernels : Prop :=
  ∀ s : Finset (Index o), (stack o s).IsTotallyUnimodular ∧ Coupled o s ℤ ∧ Coupled o s ℝ

end Assembly

/-- The same explicit output of the polynomial-time bit machine meets
both parts, for every TU input with at least one column. -/
def SignedLaminarTrees : Prop :=
  ∃ (p : TreePaths.BitMachine) (C d : ℕ), ∀ {r n : ℕ} (A : Mat ℤ r n),
    1 ≤ n → TotallyUnimodular A → ∃ o : Output,
      p.returns (TreePaths.inputBits A) (TreePaths.outputBits (o.encode n))
        (C * (1 + r + n) ^ d) ∧ Assembly.Presents o A ∧ Assembly.AllKernels o

end GroupOptimization.GeneralDeltaIP.Paper.S2
