import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.TreeData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open StarRefinement Assembly Signed

variable {n p v k : ℕ}

/-- Lemma B.1. A path lists distinct vertices and uses the prescribed edges in either direction.
The realizing graph is connected with n edges on n+1 vertices, hence a tree. -/
def RealizesPaths (K : Graph (n+1) n) (paths : Fin k → Finset (Fin n)) :=
  ArcEndpoints.Connected K ∧ ∀ i, let m := (paths i).card
    ∃ (f : Fin m ↪ Fin n) (g : Fin (m+1) ↪ Fin (n+1)),
      Set.range f = paths i ∧ ∀ j,
        -- j.castSucc and j.succ index consecutive vertices. Sym2 forgets edge orientation.
        Sym2.mk (K.head (f j)) (K.tail (f j)) = Sym2.mk (g j.castSucc) (g j.succ)

/-- Lemma B.1 (Graph realization). Construct a realizing tree in polynomial time or certify
that no such tree exists, allowing empty sets and unused edges. On success return n endpoint pairs
of vertex indices. The vertex count n + 1 is implicit. -/
theorem graphRealization :
    ∃ (q : ICode) (d e : ℕ), ∀ (n k : ℕ) (paths : Fin k → Finset (Fin n)),
      Runs q d e (n+k) (.pair (.idx n) (.vec k fun i ↦ .mask (paths i))) fun out ↦
        (out = noResult ∧ ¬∃ K, RealizesPaths K paths) ∨
        ∃ K, RealizesPaths K paths ∧
          out = withResult (.vec n fun i ↦ .endpoints (K.tail i, K.head i)) := by
  sorry

/-- Claim B.A. The simplified final binary piece fails the graphic test and is cographic
on the connected graph K. The binary columns are distinct and nonzero. -/
def CographicPiece (A : Mat ℤ p n) (K : Graph v n) :=
  let M := A.map (Int.castRingHom Binary)
  TotallyUnimodular A ∧ CompleteBelow A 3 ∧ Function.Injective M.col ∧
  (∀ j, M.col j ≠ 0) ∧ K.Connected ∧
  (¬∃ (w : ℕ) (H : Graph w n), ∀ x, M *ᵥ x = 0 ↔ Kernel (.graphic w H) x) ∧
  ∀ x, M *ᵥ x = 0 ↔ Kernel (.cographic v K) x

/-- Claims B.A and B.B. Materialize the parallel copies of a simplified representation. Each old
marker uses three different classes and must extend to every pattern. -/
def MarkedCopies {m : ℕ} (A : Mat ℤ p n) (f : Fin m → Fin n)
    (T : Fin k → Fin 3 ↪ Fin m) :=
  Function.Surjective f ∧ Pairwise (fun i j ↦ Disjoint (Set.range (T i)) (Set.range (T j))) ∧
  ∀ i, Triangle A (Finset.univ.image (f ∘ T i)) ∧
    ∀ w : Vec Binary 3, ∃ x, (A.submatrix id f).map (Int.castRingHom Binary) *ᵥ x = 0 ∧
      x ∘ T i = w

/-- Claims B.A and B.B. The three parallel classes of a marker form the star at z in K. -/
def CenteredAt {m : ℕ} (K : Graph v n) (f : Fin m → Fin n) (t : Fin 3 ↪ Fin m)
    (z : Fin v) :=
  ∀ a, a ∈ Set.range (f ∘ t) ↔ (K.head a = z ∨ K.tail a = z)

/-- Claim B.A (Marked bonds). In the final cographic piece of the proof of Theorem 5.1,
f sends each old column to its parallel class. Each marked triple T i maps to a star in K. -/
theorem markedBonds :
    ∀ (A : Mat ℤ p n) (K : Graph v n) (m : ℕ) (f : Fin m → Fin n)
      (T : Fin k → Fin 3 ↪ Fin m), CographicPiece A K → MarkedCopies A f T →
      ∀ i, ∃ z, CenteredAt K f (T i) z := by
  sorry

/-- Claim B.B. Each old or fresh triple is a directed triangle or an inward star.
Over both ℤ and ℝ its supported dependences are exactly the multiples of (1,1,1).
For a star this excludes a disconnected shore opposite its center. -/
def MarkerForm {e : ℕ} (s : Set (Fin e)) (D : Display e) :=
  LineOn s (Kernel (R := ℤ) D) ∧ LineOn s (Kernel (R := ℝ) D) ∧
  match D with
  | .graphic _ G => DirectedTriangle G s
  | .cographic _ G => Inward G s
  | .matrix _ _ => False

/-- Claim B.B. Locate an old marker together at one node. Every binary pattern on
these positions must extend to a kernel vector there, as in Lemma A.3. -/
def RealizedMarker {m b l : ℕ} (S : SignedTree m b l) (t : Fin 3 ↪ Fin m) :=
  ∃ u, ∃ g : Fin 3 ↪ Fin (S.cols u), (∀ j, S.pos u (t j) = some (g j)) ∧
    MarkerForm (Set.range g) (S.display u) ∧
    ∀ w : Vec Binary 3, ∃ y, Kernel (S.display u) y ∧ y ∘ g = w

/-- Claim B.B. A refinement has one tension node and added circulation nodes.
Both copies of every fresh triple satisfy the graph and supported-dependence conditions.
Ordering the triangles for signing is a later step. -/
def GraphForms {m b l : ℕ} (S : SignedTree m b l) :=
  (∃ w D, S.display S.tree.root = .cographic w D ∧ D.Connected ∧ D.Loopless) ∧
  (∀ u, u ≠ S.tree.root → ∃ w D, S.display u = .graphic w D ∧ D.Loopless) ∧
  ∀ u j g, S.slot u j = .triple g → MarkerForm (Set.range g) (S.display u)

/-- Claim B.B. Give each added graphic node a marked-star center in K.
At most one node is assigned to each such center. -/
def AddedNodes {m b l : ℕ} (K : Graph v n) (f : Fin m → Fin n) (T : Fin k → Fin 3 ↪ Fin m)
    (S : SignedTree m b l) :=
  let added := {u // u ≠ S.tree.root}
  ∃ center : added → Fin v,
    (∀ u, ∃ i, CenteredAt K f (T i) (center u)) ∧
    ∀ z, Set.Subsingleton {u | center u = z}

/-- Claim B.B. Encode the simplified matrix, its cographic graph with all vertices,
the class of each old copy, and the three positions of each old marker. -/
def restorationInput {m : ℕ} (A : Mat ℤ p n) (K : Graph v n) (f : Fin m → Fin n)
    (T : Fin k → Fin 3 ↪ Fin m) : Value :=
  .pair (.integerMatrix A) (.pair (.signedGraph K)
    (.pair (.vec m fun a ↦ .idx (f a).val) (.vec k fun i ↦ .vec 3 fun j ↦ .idx (T i j).val)))

/-- Claim B.B. Count vertices explicitly, including isolated ones. Each new tree edge
contributes two triples, hence six occurrences in addition to the m original elements. -/
def RestorationSize {m b l : ℕ} (S : SignedTree m b l) (limit : ℕ) :=
  let vertices := fun u ↦ match S.display u with
    | .graphic w _ | .cographic w _ => w
    | .matrix _ _ => 0
  (∑ u, S.cols u) = m + 6*l ∧
    S.encode.words + S.encode.width + (∑ u, vertices u) ≤ limit

/-- Claim B.B (Restoring parallel copies). In the final cographic piece of Claim B.A,
construct the full tree in polynomial bit time. Realize the old and fresh triples in
the prescribed graph forms, retain the binary projection and surjectivity of Lemma A.3
and add at most one graphic node per marked-star center. -/
theorem restoringParallelCopies :
    ∃ (q : ICode) (d e : ℕ), ∀ {n p v k : ℕ} (A : Mat ℤ p n) (K : Graph v n)
      (m : ℕ) (f : Fin m → Fin n) (T : Fin k → Fin 3 ↪ Fin m),
      CographicPiece A K → MarkedCopies A f T →
      let size := p+n+v+m+k
      Runs q d e size (restorationInput A K f T) fun out ↦
        ∃ (b l : ℕ) (S : SignedTree m b l), out = S.encode ∧ RestorationSize S ((size+2)^d) ∧
          BinaryTree S ∧ GraphForms S ∧ (∀ i, RealizedMarker S (T i)) ∧
          (∀ x, BinaryProjection S x ↔
            (A.submatrix id f).map (Int.castRingHom Binary) *ᵥ x = 0) ∧
          AddedNodes K f T S := by
  sorry

/-- Claim B.C (Signing two representations). Given TU representations of the same binary
kernel as in the last step of Theorem 5.1, sign the first to match over both ℝ and ℤ.
A true bit negates the corresponding column and a false bit leaves it unchanged. -/
theorem signingTwoRepresentations :
    ∃ (q : ICode) (d e : ℕ), ∀ (n p r : ℕ) (A : Mat ℤ p n) (B : Mat ℤ r n),
      TotallyUnimodular A → TotallyUnimodular B →
      (∀ x, A.map (Int.castRingHom Binary) *ᵥ x = 0 ↔ B.map (Int.castRingHom Binary) *ᵥ x = 0) →
      Runs q d e (p+r+n) (.pair (.idx n) (.pair (.integerMatrix A) (.integerMatrix B))) fun out ↦
        ∃ neg : Fin n → Bool, out = .vec n (fun i ↦ .bit (neg i)) ∧
          let s : Vec ℤ n := fun i ↦ if neg i then -1 else 1
          let M := A * diagonal s
          (∀ x, M *ᵥ x = 0 ↔ B *ᵥ x = 0) ∧
          ∀ x, Circuits.realMat M *ᵥ x = 0 ↔ Circuits.realMat B *ᵥ x = 0 := by
  sorry

end GroupOptimization.GroupConstrainedIP
