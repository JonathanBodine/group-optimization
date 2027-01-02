module

public import Challenges.DeltaModularIP.Approximation
public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Regularity

/-!
# Port readings, TU charts and signed graph lifts
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Approx

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {Y F : Type} {n k r b : ℕ}

/-! ## Allowed readings and the join at a node -/

/-- Lemma 10.5 (Tree with TU branches). The allowed readings are unrestricted for a singleton or the
empty set, and have even weight for a triple. -/
def allowed (p : ℕ) : BinarySpace (Fin p) :=
  if p = 3 then LinearMap.ker (∑ i : Fin p, LinearMap.proj i) else ⊤

/-- Lemma 10.5 (Tree with TU branches). A multigraph on numbered vertices, allowing loops and
retaining the edge labels even for parallel edges. -/
structure Graph (F : Type) where
  vertices : ℕ
  left : F → Fin vertices
  right : F → Fin vertices

/-- Lemma 10.5 (Tree with TU branches). The cut space is the row space of the binary incidence
matrix. Adding the two contributions makes each loop column zero modulo two. -/
def Graph.cut (H : Graph F) : BinarySpace F :=
  row₂ (Matrix.of fun u f ↦ (if H.left f = u then 1 else 0) + if H.right f = u then 1 else 0)

/-- Lemma 10.5 (Tree with TU branches). Physical coordinates at the center and in its k branches.
Port number a of branch j has center label (j,a). -/
structure Ports (n k : ℕ) where
  E₀ : Set (Fin n)
  X : Fin k → Set (Fin n)
  p : Fin k → ℕ

namespace Ports

variable (D : Ports n k)

/-- Lemma 10.5 (Tree with TU branches). Each element occurs in just one physical part. -/
def Partition : Prop :=
  Pairwise (fun i j ↦ Disjoint (D.X i) (D.X j)) ∧ D.E₀ = (⋃ j, D.X j)ᶜ

/-- Lemma 10.5 (Tree with TU branches). The center has its own elements and one copy of every
port. -/
abbrev Center := ↥D.E₀ ⊕ (Σ j, Fin (D.p j))

/-- Lemma 10.5 (Tree with TU branches). The branch carries its physical elements and its own
ports. -/
abbrev Side (j : Fin k) := ↥(D.X j) ⊕ Fin (D.p j)

/-- Lemma 10.5 (Tree with TU branches). The center coordinates of the j-th port set. -/
def port (j : Fin k) (a : Fin (D.p j)) : D.Center := .inr ⟨j, a⟩

/-- Lemma 10.5 (Tree with TU branches). In a join tuple the branch and center agree on every
port. -/
def Tuple (V₀ : BinarySpace D.Center) (W : ∀ j, BinarySpace (D.Side j))
    (z : D.Center → ZMod 2) (w : ∀ j, D.Side j → ZMod 2) : Prop :=
  z ∈ V₀ ∧ ∀ j, w j ∈ W j ∧ ∀ a, w j (.inr a) = z (D.port j a)

/-- Lemma 10.5 (Tree with TU branches). The join consists of the physical parts of all matching
tuples. -/
def Join (V : BinarySpace (Fin n)) (V₀ : BinarySpace D.Center)
    (W : ∀ j, BinarySpace (D.Side j)) : Prop :=
  ∀ x, x ∈ V ↔ ∃ z w, D.Tuple V₀ W z w ∧
    (∀ e : D.E₀, x e = z (.inl e)) ∧ ∀ j (e : D.X j), x e = w j (.inl e)

/-- Lemma 10.5(a) (Tree with TU branches). The physical part determines the branch vector. -/
def Determined (j : Fin k) (W : BinarySpace (D.Side j)) : Prop :=
  ∀ w ∈ W, (∀ e, w (.inl e) = 0) → ∀ a, w (.inr a) = 0

/-- Lemma 10.5(a,b) (Tree with TU branches). On each separator both projections give exactly the
allowed values, and a branch has no nonzero vector supported on its ports. -/
def Readings (V₀ : BinarySpace D.Center) (W : ∀ j, BinarySpace (D.Side j)) : Prop :=
  ∀ j, (D.p j = 0 ∨ D.p j = 1 ∨ D.p j = 3) ∧
    (W j).map (read _ Sum.inr) = allowed (D.p j) ∧ D.Determined j (W j) ∧
    V₀.map (read _ (D.port j)) = allowed (D.p j)

/-- Lemma 10.5(c) (Tree with TU branches). A singleton is a nonloop. A triple consists of the three
distinct unordered pairs on three different vertices. -/
def PortEdges (H : Graph D.Center) : Prop :=
  ∀ j, (∀ a, H.left (D.port j a) ≠ H.right (D.port j a)) ∧
    (D.p j = 3 → ∃ u v w : Fin H.vertices, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      Set.range (fun a ↦ s(H.left (D.port j a), H.right (D.port j a))) =
        {s(u, v), s(v, w), s(w, u)})

/-- Lemma 10.5(c) (Tree with TU branches). R₁₀ is represented by the ten weight-three columns in
five rows. Parallel extensions repeat any of these columns. -/
def ParallelR10 (V₀ : BinarySpace D.Center) : Prop :=
  finrank (ZMod 2) V₀ = 5 ∧
  ∃ M : Matrix (Fin 5) D.Center (ZMod 2),
    Set.range M.col = {x | (Function.support x).ncard = 3} ∧
    Submodule.span (ZMod 2) (Set.range M.row) = V₀

/-- Lemma 10.5(c) (Tree with TU branches). For a triple use the star-to-triangle map
(a₁+a₃, a₂+a₃, a₁+a₂) of the appendix. Other readings stay unchanged. -/
def recode {p : ℕ} (x : Fin p → ZMod 2) (i : Fin p) : ZMod 2 :=
  if h : p = 3 then
    let a := x ⟨0, by omega⟩
    let b := x ⟨1, by omega⟩
    let c := x ⟨2, by omega⟩
    if i.val = 0 then a + c else if i.val = 1 then b + c else a + b
  else x i

/-- Lemma 10.5(c) (Tree with TU branches). In the dual case the original center and TU branches join
to V. Their kernels join to Vᗮ, and recoding the port readings of these kernels
gives precisely the returned spaces. The physical coordinates stay fixed. -/
def RecodedKernels (V : BinarySpace (Fin n)) (V₀ : BinarySpace D.Center)
    (W : ∀ j, BinarySpace (D.Side j)) : Prop :=
  ∃ (U₀ : BinarySpace D.Center) (U : ∀ j, BinarySpace (D.Side j)),
    (∀ j, Regular (U j)) ∧ D.Readings U₀ U ∧ D.Join V U₀ U ∧
    D.Join (dual V) (dual U₀) (fun j ↦ dual (U j)) ∧
    (∀ z, z ∈ V₀ ↔ ∃ y ∈ dual U₀, (∀ e, z (.inl e) = y (.inl e)) ∧
      ∀ j a, z (D.port j a) = recode (y ∘ D.port j) a) ∧
    ∀ j w, w ∈ W j ↔ ∃ y ∈ dual (U j), (∀ e, w (.inl e) = y (.inl e)) ∧
      ∀ a, w (.inr a) = recode (y ∘ Sum.inr) a

/-- Lemma 10.5 (Tree with TU branches). Encode data on center columns in physical order, then in
branch and port order. A false bit marks each absent physical coordinate. -/
def centerData (x : D.Center → Value) : Value :=
  .pair (.vec n fun i ↦ if h : i ∈ D.E₀ then x (.inl ⟨i, h⟩) else .bit false)
    (.vec k fun j ↦ .vec (D.p j) fun a ↦ x (D.port j a))

/-- Lemma 10.5 (Tree with TU branches). Each branch output lists the neighbor, port count and TU
rows. A false bit at a physical position indicates that it belongs to another part. -/
def branchData (j : Fin k) (neighbor : ℕ) {m : ℕ} (B : Matrix (Fin m) (D.Side j) ℤ) :
    Value :=
  .pair (.idx neighbor) (.pair (.idx (D.p j)) (.vec m fun i ↦
    .pair (.vec n fun e ↦ if h : e ∈ D.X j then .rat (B i (.inl ⟨e, h⟩)) else .bit false)
      (.vec (D.p j) fun a ↦ .rat (B i (.inr a)))))

/-- Lemma 10.5(c) (Tree with TU branches). The first tag distinguishes a matrix for the R₁₀ case
from the graph case. For a graph, the second bit selects Vᗮ instead of V.
Its endpoint list gives the cut space explicitly. -/
def CenterOutput (V : BinarySpace (Fin n)) (V₀ : BinarySpace D.Center)
    (W : ∀ j, BinarySpace (D.Side j)) (out : Value) : Prop :=
  (D.Join V V₀ W ∧ D.ParallelR10 V₀ ∧ (∀ j, D.p j ≠ 3) ∧
    ∃ (m : ℕ) (M : Matrix (Fin m) D.Center ℤ), row₂ M = V₀ ∧
      out = .pair (.bit false) (.vec m fun i ↦ D.centerData fun e ↦ .rat (M i e))) ∨
  ∃ (H : Graph D.Center) (useDual : Bool), V₀ = H.cut ∧ D.PortEdges H ∧
    D.Join (if useDual then dual V else V) V₀ W ∧
    (useDual = true → D.RecodedKernels V V₀ W) ∧
    out = .pair (.bit true) (.pair (.bit useDual) (.pair (.idx H.vertices)
      (D.centerData fun e ↦ .pair (.idx (H.left e).val) (.idx (H.right e).val))))

end Ports

/-! ## TU blocks with terminal coordinates -/

/-- Section 10.3. The number of interval columns in Jᵣ for r = 0, 1, 2. -/
def portCount (r : ℕ) := if r = 2 then 3 else r

/-- Lemma 10.6 (Terminal test). The unit columns in order, followed for r = 2 by their sum. -/
def J (r : ℕ) : Matrix (Fin r) (Fin (portCount r)) ℤ :=
  Matrix.of fun i t ↦ if t.val = i.val ∨ t.val = 2 then 1 else 0

/-- Lemma 10.6 (Terminal test). A TU matrix normalized at the given basis columns. -/
def TUChart (T : Matrix (Fin b) Y ℤ) (I : Fin b → Y) : Prop :=
  TU T ∧ T.submatrix id I = 1

/-- Section 10.3. Join each pivot to the nonbasis columns with nonzero
entry in its row, including isolated columns in the vertex set. -/
def chartGraph (T : Matrix (Fin b) Y ℤ) (I : Fin b → Y) : SimpleGraph Y :=
  SimpleGraph.fromRel fun u v ↦ ∃ i, u = I i ∧ v ∉ Set.range I ∧ T i v ≠ 0

/-- Lemma 10.7 (Substituting terminal coordinates) and Lemma 10.8 (Signing nested TU lifts). A
chart with r extra rows for terminal coordinates. Both matrices are integral since they are
submatrices of a TU matrix. -/
structure Block (Y : Type) where
  b : ℕ
  r : ℕ
  I : Fin b → Y
  T : Matrix (Fin b) Y ℤ
  A : Matrix (Fin r) Y ℤ

namespace Block

variable (B : Block Y)

/-- Lemma 10.7 (Substituting terminal coordinates). The stacked matrix on the physical
coordinates. -/
def stack := B.T.fromRows B.A

/-- Lemma 10.7 (Substituting terminal coordinates). Adjoin the ports, with the interval matrix
in the lower right. -/
def withPorts := fromBlocks B.T 0 B.A (J B.r)

/-- Lemma 10.7 (Substituting terminal coordinates) and Lemma 10.8 (Signing nested TU lifts). The
connected TU chart, full physical row rank and the TU test with at most two terminal rows. -/
def Good : Prop :=
  TUChart B.T B.I ∧ (chartGraph B.T B.I).Connected ∧ B.r ≤ 2 ∧
    (∀ i j, B.A i (B.I j) = 0) ∧ LinearIndependent ℚ (overQ B.stack).row ∧ TU B.withPorts

end Block

/-- Lemma 10.8 (Signing nested TU lifts). The two nested lifts have ratio one and the specified
binary reductions. -/
def Nested [Fintype Y] (B : Block Y) (U' U'' : RationalSpace Y) : Prop :=
  U' ≤ U'' ∧ μ U' = 1 ∧ μ U'' = 1 ∧ bin U' = bin (row B.T) ∧ bin U'' = bin (row B.stack)

/-! ## Signed incidence matrices -/

namespace Graph

variable (H : Graph F)

/-- Theorem 10.9 (Approximation by a signed incidence matrix). Only nonloops in the support of ρ
contribute vertices. -/
def touched (ρ : F → ℚ) : Set (Fin H.vertices) :=
  {u | ∃ f, ρ f ≠ 0 ∧ H.left f ≠ H.right f ∧ (u = H.left f ∨ u = H.right f)}

/-- Theorem 10.9 (Approximation by a signed incidence matrix). The error measured relative to
the cut space of H. -/
def β' [Fintype F] (U : RationalSpace F) := dist (bin U) H.cut + Nat.log 2 (μ U)

/-- Theorem 10.9(a) (Approximation by a signed incidence matrix). Keep a subset of the vertices
of H and choose end signs. This parametrizes exactly the incidence matrices with the required
support. -/
structure Lift where
  keep : Set (Fin H.vertices)
  ε : F → ℤˣ
  ε' : F → ℤˣ

namespace Lift

variable {H} (P : H.Lift)

/-- Theorem 10.9(a) (Approximation by a signed incidence matrix). Loop columns vanish. Each
other column has precisely the signed entries at the retained endpoints, which can number zero,
one or two. -/
def matrix : Matrix P.keep F ℤ :=
  Matrix.of fun u f ↦ if H.left f = H.right f then 0 else
    (if H.left f = u.val then (P.ε f : ℤ) else 0) +
      (if H.right f = u.val then (P.ε' f : ℤ) else 0)

/-- Theorem 10.9(b) (Approximation by a signed incidence matrix). Edges of the pair graph have
two distinct retained ends. -/
def Pair (f : F) : Prop :=
  H.left f ≠ H.right f ∧ H.left f ∈ P.keep ∧ H.right f ∈ P.keep

/-- Theorem 10.9(b) (Approximation by a signed incidence matrix). The graph of pairs has sign
−εε' on each such edge. -/
def pairs : SignedGraph P.keep {f // P.Pair f} where
  left f := ⟨H.left f.val, f.property.2.1⟩
  right f := ⟨H.right f.val, f.property.2.2⟩
  ε f := P.ε f.val
  ε' f := P.ε' f.val

/-- Theorem 10.9 (Approximation by a signed incidence matrix). Every retained vertex can reach a
half-edge along pair columns, possibly in zero steps. This includes isolated vertices. -/
def Rooted : Prop :=
  ∀ u : P.keep, ∃ (w : P.keep) (f : F),
    Relation.ReflTransGen (fun x y ↦ ∃ e, P.pairs.Joins e x y) u w ∧
    Function.support (P.matrix.col f) = {w}

/-- Theorem 10.9 (Approximation by a signed incidence matrix). A row for each retained vertex, a
false bit for each deleted vertex, in the original vertex order. -/
def output {n : ℕ} {H : Graph (Fin n)} (P : H.Lift) : Value :=
  .pair (.vec H.vertices fun u ↦ .bit (decide (u ∈ P.keep)))
    (.vec H.vertices fun u ↦
      if h : u ∈ P.keep then .integerVector (P.matrix ⟨u, h⟩) else .bit false)

end Lift

/-- Theorem 10.9 (Approximation by a signed incidence matrix). The input consists of the row
basis, the two endpoints of every edge and the list of relations, supplied as fractions. -/
def liftInput {m : ℕ} (H : Graph (Fin n)) (B : Matrix (Fin r) (Fin n) ℤ)
    (R : Fin m → IP.Fractions n) : Value :=
  .pair (.integerMatrix B) (.pair (.pair (.idx H.vertices)
    (.vec n fun f ↦ .pair (.idx (H.left f).val) (.idx (H.right f).val)))
    (.vec m fun i ↦ .fractions (R i)))

/-- Theorem 10.9(b,c) (Approximation by a signed incidence matrix). The pair graph obeys the
packing bound, all specified relations survive, and K' bounds both distance and the logarithm of
μ. -/
def LiftOutput {m : ℕ} (H : Graph (Fin n)) (U : RationalSpace (Fin n))
    (R : Fin m → IP.Fractions n) (K' : ℕ) (out : Value) : Prop :=
  ∃ P : H.Lift, P.Rooted ∧ P.pairs.PackingAtMost K' ∧
    (∀ i, overQ P.matrix *ᵥ (R i).val = 0) ∧ dist U (row P.matrix) ≤ K' ∧
    μ (row P.matrix) ≤ 2 ^ K' ∧ out = P.output

/-- Theorem 10.9 (Approximation by a signed incidence matrix), last sentence. With no prescribed
relations there are instances with arbitrarily large β' where even the best rooted matrix of the
required support has distance at least a fixed positive fraction of β'. -/
def LinearLowerBound : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ b : ℕ, ∃ (n r : ℕ) (H : Graph (Fin n))
    (B : Matrix (Fin r) (Fin n) ℤ), LinearIndependent ℚ (overQ B).row ∧
    b ≤ H.β' (row B) ∧ ∀ P : H.Lift, P.Rooted →
      H.β' (row B) ≤ c * dist (row B) (row P.matrix)

end Graph

/-- Lemma 10.10 (Small charts at fixed μ). The rows of the chart C reduce to a basis of
`bin L`. The first output array stores the reduced numerators and denominators of C.
The second stores the same entries in rational registers. -/
def SmallCharts (D : ℕ) (L : RationalSpace (Fin n)) (r : ℕ) (out : Value) : Prop :=
  ∃ (I : Fin r → Fin n) (C : Matrix (Fin r) (Fin n) ℚ),
    Chart L I Cᵀ ∧
    (∀ i j, (C i j).num.natAbs ≤ D ∧ 1 ≤ (C i j).den ∧ (C i j).den ≤ D) ∧
    (∀ i j, Odd (C i j).den) ∧
    LinearIndependent (ZMod 2) (C.map (reduceRat 2)).row ∧
    binarySpan (C.map (reduceRat 2)) = bin L ∧
    let reduced : Fin r → IP.Fractions n := fun i ↦
      ⟨fun j ↦ (C i j).num, fun j ↦ (C i j).den, fun j ↦ (C i j).den_pos⟩
    out = .pair (.vec r fun i ↦ .fractions (reduced i))
      (.vec r fun i ↦ .rats (C i))

end GroupOptimization.DeltaModularIP.Approx

namespace GroupOptimization.DeltaModularIP.ApproxApp

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {X Y S : Type}

/-- Lemma 10.5 (Tree with TU branches). A separator has zero, one or three ports. -/
def Separator (S : Type) [Fintype S] : Prop :=
  Fintype.card S = 0 ∨ Fintype.card S = 1 ∨ Fintype.card S = 3

/-- Lemma 10.5 (Tree with TU branches). The allowed values are the even triples on three ports
and all readings on at most one port. On the empty set there is only the zero word. -/
def allowed (S : Type) [Fintype S] : BinarySpace S :=
  if Fintype.card S = 3 then
    LinearMap.ker (∑ s : S, LinearMap.proj s : (S → ZMod 2) →ₗ[ZMod 2] ZMod 2)
  else ⊤

/-- Lemma 10.5(a) (Tree with TU branches). Project a space on X ∪ S onto the ports S. -/
def portReadings (V : BinarySpace (X ⊕ S)) : BinarySpace S :=
  V.map (read (ZMod 2) Sum.inr)

/-- Lemma 10.5 (Tree with TU branches) and Claim E.A (Joining row spaces). Match the two copies
of each port by setting the difference of their readings to zero, then keep just X and Y. -/
def join (V₁ : BinarySpace (X ⊕ S)) (V₂ : BinarySpace (Y ⊕ S)) : BinarySpace (X ⊕ Y) :=
  let mismatch := read (ZMod 2) (Sum.inl ∘ Sum.inr : S → (X ⊕ S) ⊕ (Y ⊕ S)) -
    read (ZMod 2) (Sum.inr ∘ Sum.inr)
  (directSum V₁ V₂ ⊓ LinearMap.ker mismatch).map (read (ZMod 2) (Sum.map Sum.inl Sum.inl))

/-- Lemma 10.5(a) (Tree with TU branches) and (E.1). The side realizes every allowed reading and no
nonzero word is supported entirely on its ports. -/
def SideProperties [Fintype S] (V : BinarySpace (X ⊕ S)) : Prop :=
  portReadings V = allowed S ∧ ∀ w ∈ V, w ∘ Sum.inl = 0 → w ∘ Sum.inr = 0

/-- Claim E.B (Joining TU matrices). Write the columns of the first set followed
by those of the second set, in their given orders. -/
def columnArray {m n k : ℕ} (T : Matrix (Fin m) (Fin n ⊕ Fin k) ℤ) : Value :=
  .integerMatrix (T.submatrix id finSumFinEquiv.symm)

/-- Claim E.B. Supply the two physical sizes and the separator size even for
zero-row matrices. The two arrays put their ports last, in corresponding order. -/
def joinInput {m₁ m₂ n₁ n₂ k : ℕ} (T₁ : Matrix (Fin m₁) (Fin n₁ ⊕ Fin k) ℤ)
    (T₂ : Matrix (Fin m₂) (Fin n₂ ⊕ Fin k) ℤ) : Value :=
  .pair (.idx n₁) (.pair (.idx n₂) (.pair (.idx k) (.pair (columnArray T₁) (columnArray T₂))))

/-- Lemma 10.6 (Terminal test). Index the columns of Jᵣ by nonempty intervals.
For r = 0 there are none, for r = 1 just [1], and for r = 2 they are e₁, e₂ and e₁ + e₂. -/
def J (r : ℕ) : Matrix (Fin r) {p : Fin r × Fin r // p.1 ≤ p.2} ℚ :=
  Matrix.of fun i p ↦ if p.val.1 ≤ i ∧ i ≤ p.val.2 then 1 else 0

/-- Lemma 10.8 (Signing nested TU lifts). In the graph of a chart, the basis
column B i is adjacent to the nonbasis columns with a nonzero entry in row i. -/
def chartGraph {m : ℕ} (T : Matrix (Fin m) Y ℚ) (B : Fin m ↪ Y) : SimpleGraph Y :=
  SimpleGraph.fromRel fun a b ↦ ∃ i, a = B i ∧ b ∉ Set.range B ∧ T i b ≠ 0

/-- Claim E.C (Diagonal invariance). The rational row span of a rational matrix. -/
def rowQ {I : Type} (T : Matrix I Y ℚ) : RationalSpace Y :=
  Submodule.span ℚ (Set.range T.row)

/-- Theorem 10.9 (Approximation by a signed incidence matrix), Step 4. In the rooted
forest Υ each child has just one parent and the depth decreases towards the root. -/
structure LiftForest (V Υ : Type) where
  child : Υ → V
  parent : Υ → V
  uniqueParent : Function.Injective child
  depth : V → ℕ
  closer : ∀ t, depth (parent t) < depth (child t)

variable {V Υ : Type}

/-- Theorem 10.9, Steps 4–5. The signs at the ends of an edge and on the
diagonal of a forest chart belong to {1, −1}. -/
def Sign (x : ℚ) : Prop := x = 1 ∨ x = -1

/-- Theorem 10.9, Step 4. Apply the diagonal matrix Ψα to a forest column. -/
def Ψ (α z : Υ → ℚ) : Υ → ℚ := fun t ↦ α t * z t

namespace LiftForest

variable (F : LiftForest V Υ)

/-- Theorem 10.9, Step 4. The undirected subforest with edge set D. -/
def graph (D : Set Υ) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v ↦ ∃ t ∈ D, F.child t = u ∧ F.parent t = v

/-- Theorem 10.9, Step 4. The root of the component of u has no parent. -/
def RootOf (o u : V) : Prop :=
  o ∉ Set.range F.child ∧ (F.graph Set.univ).Reachable o u

/-- Theorem 10.9, Step 4. The root path of u uses t exactly when deleting t
leaves u on the child side. Its indicator is τᵤ. -/
def τ (u : V) : Υ → ℚ :=
  fun t ↦ if (F.graph {t}ᶜ).Reachable u (F.child t) then 1 else 0

/-- Theorem 10.9, Steps 5–6. The signed path vector τ for traversal from u to w
counts child-to-parent edges positively and parent-to-child edges negatively. -/
def pathVector (u w : V) : Υ → ℚ := F.τ u - F.τ w

/-- Theorem 10.9, Step 5(iii). Contract all edges outside D. The new vertices are
the components of the contracted edges and bar sends a vertex to its component. -/
def bar (D : Set Υ) : V → (F.graph Dᶜ).ConnectedComponent :=
  (F.graph Dᶜ).connectedComponentMk

/-- Theorem 10.9, Step 5(iii), (E.3). Restrict a column to D, multiply each
retained row by αᵢ and apply the child-minus-parent incidence map after contraction. -/
def contracted [Fintype Υ] (D : Set Υ) (αᵢ z : Υ → ℚ) :
    (F.graph Dᶜ).ConnectedComponent → ℚ :=
  ∑ t ∈ D.toFinset, (αᵢ t * z t) •
    (Pi.single (F.bar D (F.child t)) (1 : ℚ) - Pi.single (F.bar D (F.parent t)) (1 : ℚ))

end LiftForest

end GroupOptimization.DeltaModularIP.ApproxApp
