import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
-- Corollary 2.4 defines IP.Instance.Centered, the hypothesis of Claims 5.A and 5.B.
import Challenges.GroupConstrainedIP.BoundedDisplacements
import Challenges.GroupConstrainedIP.Lemmas.TreeData
import Challenges.GroupConstrainedIP.Lemmas.TableData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM.Machine
open scoped Classical

open Assembly Signed Circuits Ports ResiduePatterns

variable {n b k : ℕ}

/-- Section 5.2. Common coordinates for a subtree. Unused coordinates are ignored. -/
abbrev Coordinates (n k : ℕ) := Fin n ⊕ Fin k × Fin 3

/-- Section 5.2. Keep the original elements and one trace per internal or outgoing edge. -/
def scope (S : SignedTree n b k) (U : Finset (Fin b)) : Set (Coordinates n k) :=
  {a | ∃ u ∈ U, Sum.elim (fun i ↦ (S.pos u i).isSome = true)
    (fun j ↦ S.incident u j.1) a}

/-- Section 5.2. Match traces precisely where both ends belong to U.
For a singleton the last two entries are redundant and for an empty marker all are zero. -/
def Joint {R : Type} [CommRing R] (S : SignedTree n b k) (U : Finset (Fin b))
    (x : Coordinates n k → R) :=
  ∀ u ∈ U, ∃ y, Kernel (S.display u) y ∧
    (∀ a i, S.pos u a = some i → y i = x (.inl a)) ∧
    ∀ j, S.incident u j → ∀ i, (S.slot u j).trace y i = x (.inr (j,i))

/-- Section 5.2. Original elements in column order, then three entries per tree edge.
This fixed order also encodes a subset by a bit at each position. -/
def coordinateArray (a : Coordinates n k → Value) : Value :=
  .pair (.vec n fun i ↦ a (.inl i)) (.vec k fun j ↦ .vec 3 fun i ↦ a (.inr (j,i)))

/-- Lemmas 5.2 and 5.3. A TU entry is −1, 0 or 1. Two bits indicate negative and
positive entries, respectively. Positions outside the indicated submatrix are zero. -/
def tuEntry (a : ℤ) : Value := .pair (.bit (decide (a < 0))) (.bit (decide (0 < a)))

/-- Lemma 5.2. Return all rows, using the coordinate order of the tree. The vector
length records the row count even when the node has no variables. -/
def replacementOutput {p : ℕ} {I : Set (Coordinates n k)} (A : Matrix (Fin p) I ℤ) : Value :=
  .vec p fun r ↦ coordinateArray fun i ↦ tuEntry (if h : i ∈ I then A r ⟨i,h⟩ else 0)

/-- Lemma 5.2 (Replacing the marker sets at one node). Construct the replacement TU
system in polynomial bit time from the signed tree and node. Its kernel is exactly the
trace image over both ℤ and ℝ, including integral lifts in the first case. -/
theorem replacingMarkerSets :
    ∃ (q : ICode) (d e : ℕ), ∀ {n b k : ℕ} (S : SignedTree n b k), S.Valid → ∀ u,
      let I := scope S {u}
      let input := Value.pair S.encode (.idx u.val)
      let size := input.words + input.width
      Runs q d e size input fun out ↦
        ∃ (p : ℕ) (A : Matrix (Fin p) I ℤ), p ≤ (size+2)^d ∧ out = replacementOutput A ∧
          TotallyUnimodular A ∧
          (∀ x, A *ᵥ (fun i ↦ x i.val) = 0 ↔ Joint S {u} x) ∧
          ∀ x, realMat A *ᵥ (fun i ↦ x i.val) = 0 ↔ Joint S {u} x := by
  sorry

/-- Lemma 5.3. Connected by tree edges within U, expressed by the absence of a cut. -/
def Subtree (S : SignedTree n b k) (U : Finset (Fin b)) :=
  U.Nonempty ∧ ∀ W : Finset (Fin b), W ⊂ U → W.Nonempty →
    ∃ j, S.tree.parent j ∈ U ∧ S.tree.child j ∈ U ∧
      ¬(S.tree.parent j ∈ W ↔ S.tree.child j ∈ W)

/-- Lemma 5.3. Project the joint solutions onto the retained coordinates I. -/
def jointImage (S : SignedTree n b k) (U : Finset (Fin b)) (I : Set (Coordinates n k))
    {R : Type} [CommRing R] (y : I → R) :=
  ∃ x, Joint S U x ∧ ∀ i : I, x i.val = y i

/-- Lemma 5.3. Projection onto J is bijective on the real image. -/
def ImageBasis (S : SignedTree n b k) (U : Finset (Fin b)) (I : Set (Coordinates n k))
    (J : Finset I) :=
  ∀ z : J → ℝ, ∃! y, jointImage S U I y ∧ ∀ i : J, y i.val = z i

/-- Lemma 5.3. Look up a tree coordinate in a specified block of I. Failure means
that the corresponding position in the full array is padding. -/
def blockIndex {I : Set (Coordinates n k)} (J : Finset I) (i : Coordinates n k) : Option J :=
  if hi : i ∈ I then
    if hj : (⟨i,hi⟩ : I) ∈ J then some ⟨⟨i,hi⟩,hj⟩ else none
  else none

/-- Lemma 5.3. The basis search receives only the tree and masks for U and I. -/
def projectionInput (S : SignedTree n b k) (U : Finset (Fin b)) (I : Set (Coordinates n k)) :=
  Value.pair S.encode (.pair (.mask U) (coordinateArray fun i ↦ .bit (decide (i ∈ I))))

/-- Lemma 5.3. The basis mask has a bit for every tree coordinate and is zero off I. -/
def basisMask {I : Set (Coordinates n k)} (J : Finset I) :=
  coordinateArray fun i ↦ .bit (blockIndex J i).isSome

/-- Lemma 5.3. Encode P in tree order. Rows outside I ∖ J and columns outside J are
padding. Restricting to the supplied masks recovers all the entries of P. -/
def projectionOutput (I : Set (Coordinates n k)) (J : Finset I) (P : Matrix ↥(Jᶜ) J ℤ) :=
  coordinateArray fun r : Coordinates n k ↦ coordinateArray fun c : Coordinates n k ↦
    match blockIndex Jᶜ r, blockIndex J c with
    | some i, some j => tuEntry (P i j)
    | _, _ => tuEntry 0

/-- Lemma 5.3. With Jᶜ taken inside I, the TU matrix [−P I] describes the projected
joint solutions over both rings. Over ℤ the equivalence includes integral lifting. -/
def JointProjection (S : SignedTree n b k) (U : Finset (Fin b)) (I : Set (Coordinates n k))
    (J : Finset I) (P : Matrix ↥(Jᶜ) J ℤ) :=
  TotallyUnimodular ((-P).fromCols (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ)) ∧
  -- Over ℤ the equation y_{I ∖ J} = P y_J also guarantees an integral lift.
  (∀ y : I → ℤ, jointImage S U I y ↔
    (fun i : ↥(Jᶜ) ↦ y i.val) = P *ᵥ (fun i ↦ y i.val)) ∧
  -- Over ℝ the same equation y_{I ∖ J} = P y_J uses P cast to the reals.
  ∀ y : I → ℝ, jointImage S U I y ↔
    (fun i : ↥(Jᶜ) ↦ y i.val) = realMat P *ᵥ (fun i ↦ y i.val)

/-- Lemma 5.3. The basis search returns J and P together from just S, U and I. -/
def ChoosesBasis (q : ICode) (d e : ℕ) (S : SignedTree n b k) (U : Finset (Fin b))
    (I : Set (Coordinates n k)) :=
  let input := projectionInput S U I
  Runs q d e (input.words + input.width) input fun out ↦
    ∃ (J : Finset I) (P : Matrix ↥(Jᶜ) J ℤ), ImageBasis S U I J ∧
      JointProjection S U I J P ∧ out = .pair (basisMask J) (projectionOutput I J P)

/-- Lemma 5.3. When J is supplied, compute the projection on that very basis. -/
def ProjectsOnBasis (q : ICode) (d e : ℕ) (S : SignedTree n b k) (U : Finset (Fin b))
    (I : Set (Coordinates n k)) (J : Finset I) :=
  let input := Value.pair (projectionInput S U I) (basisMask J)
  Runs q d e (input.words + input.width) input fun out ↦
    ∃ P : Matrix ↥(Jᶜ) J ℤ, JointProjection S U I J P ∧ out = projectionOutput I J P

/-- Lemma 5.3 (Joint TU system). From the tree, connected subtree U and retained
coordinates I, construct a coordinate basis J and its matrix P in polynomial bit time.
For every supplied basis J one can also construct P within the same polynomial bounds. -/
theorem jointTUSystem :
    ∃ (choose project : ICode) (d e : ℕ), ∀ {n b k : ℕ} (S : SignedTree n b k), S.Valid →
      ∀ U, Subtree S U → ∀ (I : Set (Coordinates n k)), I ⊆ scope S U →
        ChoosesBasis choose d e S U I ∧
        ∀ J, ImageBasis S U I J → ProjectsOnBasis project d e S U I J := by
  sorry

/-- Standing hypotheses of the proof of Theorem 1.1 after Corollary 2.4 and Theorem 5.1.
The zero-column case has already been settled by substitution. -/
def CenteredTree (I : Center.Data) (S : SignedTree I.n b k) :=
  1 ≤ I.n ∧ I.problem.Centered ∧ TotallyUnimodular I.sys.T ∧ S.Valid ∧
  (∀ z, I.sys.T *ᵥ z = 0 ↔ S.Matched z) ∧ (∀ z, realMat I.sys.T *ᵥ z = 0 ↔ S.Matched z)

/-- Claim 5.A (Simultaneous proximity). In the proof of Theorem 1.1 take the centered
instance of Corollary 2.4 with N ≥ 1 and the signed decomposition of Theorem 5.1.
If the label is attainable, one optimum satisfies (5.2) on every edge at once. -/
theorem simultaneousProximity :
    ∀ (I : Center.Data) (S : SignedTree I.n b k), CenteredTree I S → (∃ x, I.problem.Feasible x) →
      ∃ x, Joint S Finset.univ x ∧ I.problem.Correct (.optimal (x ∘ Sum.inl)) ∧
        ∀ j i, (x (.inr (j,i))).natAbs ≤ I.L.m-1 := by
  sorry

/-- Section 5.4. Branch below u, including u. -/
def branchAt (S : SignedTree n b k) (u : Fin b) :=
  Finset.univ.filter fun v ↦ ∀ j, S.tree.child j = u → v ∈ S.tree.branch j

/-- Section 5.4. Match the node solutions below u, impose the original box and
(5.2), and pad coordinates outside the subtree by zero. -/
def SubtreeSolution (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (x : Coordinates I.n k → ℤ) :=
  let U := branchAt S u
  Joint S U x ∧ (∀ i, i ∉ scope S U → x i = 0) ∧
  Within I.sys.lower I.sys.upper (x ∘ Sum.inl) ∧
  ∀ j i, (x (.inr (j,i))).natAbs ≤ I.L.m-1

/-- Section 5.4. The parent trace is zero at the root. Elsewhere it is the
trace on the edge whose child is u. -/
def ParentTrace (S : SignedTree n b k) (u : Fin b) (q : Triple) (x : Coordinates n k → ℤ) :=
  (u = S.tree.root → q = 0) ∧ ∀ j, S.tree.child j = u → ∀ i, q i = x (.inr (j,i))

/-- Claim 5.B. An assignment with parent trace q, label h and cost a.
Only the original elements contribute to the label and cost. -/
def SubtreeEntry (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (q : Triple) (h : I.L.G) (a : ℚ) (x : Coordinates I.n k → ℤ) :=
  SubtreeSolution I S u x ∧ ParentTrace S u q x ∧
  evaluate I.L.γ (x ∘ Sum.inl) = h ∧ evaluate I.c.val (x ∘ Sum.inl) = a

/-- Claim 5.B. Exactly the attainable minima, with missing pairs implicit. -/
def SubtreeTable (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b) (C : Table I.L.G) :=
  ∀ q h a, C.offers q h a ↔
    (∃ x, SubtreeEntry I S u q h a x) ∧ ∀ b x, SubtreeEntry I S u q h b x → a ≤ b

/-- Claim 5.B. Supply the centered data, tree, node and its child tables in edge order.
False is a dummy entry at each edge that does not lead to a child of u. -/
def childTableInput (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (C : Fin k → Table I.L.G) (a : ∀ j, Fractions (C j).size) :=
  Value.pair I.input (.pair S.encode (.pair (.idx u.val)
    (.vec k fun j ↦ if S.tree.parent j = u then menu I.L.e (C j) (a j) else .bit false)))

/-- Claim 5.B. Restrict x to the subtree below edge j, keeping the trace on j
and padding all coordinates outside the subtree by zero. -/
def childRestriction (S : SignedTree n b k) (j : Fin k) (x : Coordinates n k → ℤ) :=
  let below := scope S (branchAt S (S.tree.child j))
  fun t ↦ if t ∈ below then x t else 0

/-- Claim 5.B. The restriction below j attains the selected child entry. -/
def AttainsChildEntry (I : Center.Data) (S : SignedTree I.n b k) (j : Fin k)
    (x : Coordinates I.n k → ℤ) (row : Entry I.L.G) :=
  SubtreeEntry I S (S.tree.child j) row.q row.h row.c (childRestriction S j x)

/-- Claim 5.B. One assignment x attains the parent row. Its restriction at u is
the displayed local vector y, and its restriction below each child attains the
selected row of that child's table. Coordinates outside that subtree are padded by zero. -/
def AttainsRow (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (C : Fin k → Table I.L.G) (row : Entry I.L.G) (y : Vec ℤ (S.cols u))
    (idx : ∀ j, Option (Fin (C j).size)) :=
  ∃ x, SubtreeEntry I S u row.q row.h row.c x ∧ Kernel (S.display u) y ∧
    (∀ a l, S.pos u a = some l → y l = x (.inl a)) ∧
    (∀ j, S.incident u j → ∀ a, (S.slot u j).trace y a = x (.inr (j,a))) ∧
    ∀ j, S.tree.parent j = u → ∃ r, idx j = some r ∧ AttainsChildEntry I S j x ((C j).row r)

/-- Claim 5.B. For each finite parent row i store one vector y i at u and, on
each child edge j, the index idx i j of a minimizing row in child table C j.
A missing index is allowed only off the child edges of u. -/
def tableWithChoices (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (C : Fin k → Table I.L.G) (T : Table I.L.G) (c : Fractions T.size)
    (y : Fin T.size → Vec ℤ (S.cols u)) (idx : Fin T.size → ∀ j, Option (Fin (C j).size)) :=
  Value.pair (menu I.L.e T c) (.vec T.size fun i ↦
    .pair (.integerVector (y i)) (.vec k fun j ↦ .occurrence (idx i j)))

/-- Claim 5.B. Every finite entry has its displayed cost and attaining choices. -/
def AttainingTable (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b)
    (C : Fin k → Table I.L.G) (out : Value) :=
  ∃ (T : Table I.L.G) (c : Fractions T.size) (y : Fin T.size → Vec ℤ (S.cols u))
    (idx : Fin T.size → ∀ j, Option (Fin (C j).size)),
    SubtreeTable I S u T ∧ TURealizable T ∧ out = tableWithChoices I S u C T c y idx ∧
    ∀ i, c.val i = (T.row i).c ∧ AttainsRow I S u C (T.row i) (y i) (idx i)

/-- Claim 5.B (Table computation). In the proof of Theorem 1.1 take the centered instance
of Corollary 2.4 with N ≥ 1 and the signed decomposition of Theorem 5.1. Impose (5.2)
before taking minima. Given the child tables, compute the TU-realizable parent table
and an attaining local assignment with child entries for every finite row. Use
degrees computable from the group order and a coefficient that may depend on G. -/
theorem tableComputation :
    ∃ (code : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ coeff : ℕ,
      ∀ (b k : ℕ) (I : Center.Data) (S : SignedTree I.n b k) (u : Fin b),
        (I.L.G ≃+ G) → CenteredTree I S →
        let child := fun j ↦ S.tree.parent j = u
        ∀ (C : Fin k → Table I.L.G) (a : ∀ j, Fractions (C j).size),
          (∀ j, child j → SubtreeTable I S (S.tree.child j) (C j) ∧
            ∀ i, (a j).val i = ((C j).row i).c) →
          let input := childTableInput I S u C a
          Runs code (time I.L.m) (bits I.L.m) input.words input (AttainingTable I S u C) coeff := by
  sorry

end GroupOptimization.GroupConstrainedIP
