import GroupOptimization.GroupConstrainedIP.Lemmas.MarkedBonds

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open StarRefinement Assembly Signed

variable {n p v k : ℕ}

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
  rintro A K m f T ⟨_, hcomp, hinj, hnz, _, _, hker⟩ hT i
  obtain ⟨z, hz⟩ := Bonds.star ((hT.2.2 i).1) hcomp hinj hnz hker
  exact ⟨z, fun a ↦ by simpa [Set.mem_range] using hz a⟩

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

end GroupOptimization.GroupConstrainedIP
