module

public import GroupOptimization.Statements.LinkageWall
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace GroupOptimization.BrambleWall

open GroupOptimization.DirectedPaths GroupOptimization.LinkageWall

universe u

variable {V : Type u}

/-- Every ordered pair of vertices in the nonempty set `B` is joined inside `B`.
A singleton path witnesses reachability from a vertex to itself. -/
def SimpleIsStronglyConnectedSet (D : Digraph V) (B : Finset V) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, ∃ P : DirPath D,
    P.start = x ∧ P.finish = y ∧ ∀ w ∈ P.verts, w ∈ B

/-- Every member is strong and any two members share a vertex. -/
def SimpleIsIntersectingBramble [DecidableEq V] (D : Digraph V) (ℬ : Finset (Finset V)) : Prop :=
  (∀ B ∈ ℬ, SimpleIsStronglyConnectedSet D B) ∧
  ∀ B ∈ ℬ, ∀ C ∈ ℬ, (B ∩ C).Nonempty

/-- Every vertex set meeting all members of `ℬ` has at least `T` vertices. -/
def SimpleHittingNumberGe [DecidableEq V] (ℬ : Finset (Finset V)) (T : ℕ) : Prop :=
  ∀ X : Finset V, (∀ B ∈ ℬ, (B ∩ X).Nonempty) → T ≤ X.card

/-- At the prescribed hitting threshold, the same path hits every member and contains
all `d` terminals of an ambient well-linked set. -/
def HittingPathTerminals : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : SimpleDigraph V) (ℬ : Finset (Finset V)),
      SimpleIsIntersectingBramble D.val ℬ → SimpleHittingNumberGe ℬ (2 * d * (d + 1)) →
        ∃ (P : DirPath D.val) (A : Finset V),
          (∀ B ∈ ℬ, (B ∩ P.verts.toFinset).Nonempty) ∧
          A ⊆ P.verts.toFinset ∧ A.card = d ∧ WellLinked D.val A

/-- The second alternative of the dichotomy, with all witnesses in the ambient digraph. -/
def LinkageAlternative [DecidableEq V] (D : Digraph V) (z K : ℕ) : Prop :=
  ∃ (A : Finset V) (p r : ℕ) (P : Linkage D p) (Q : Linkage D r),
    1 ≤ p ∧ WellLinked D A ∧ AnchoredAt Q A ∧ RelMinimal P Q.arcGraph ∧
    CommonContacts P Q z (K * p)

open scoped Classical

/-- The bound `B(p,δ)` for the fixed parameters `z,K`. -/
noncomputable def intersectionBound (z K p : ℕ) (δ : ℝ) : ℕ :=
  ⌈(K : ℝ) * p * (2 / δ) ^ z⌉₊

/-- Count each reference index once if its path meets at least `δ * p` distinct
members of the rerouted linkage, including meetings at endpoints. -/
noncomputable def heavyReferenceCount {D H : Digraph V} {p r : ℕ}
    (P : Linkage H p) (Q : Linkage D r) (δ : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin r ↦
    let contacts := Finset.univ.filter fun i : Fin p ↦
      ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts
    δ * p ≤ (contacts.card : ℝ)).card

/-- The reference lies in `H` and has its heads and tails in the ambient `D`.
Both the input and replacement are linkages in `H` with the same two endpoint sets.
Subgraphs can be represented on the ambient vertex type by leaving omitted vertices
isolated. The prescribed endpoints already belong to the subgraph. -/
def IntersectionRerouting [DecidableEq V] (D : Digraph V) (A : Finset V) (z K : ℕ) : Prop :=
  ∀ (δ : ℝ) (p r : ℕ), 0 < δ → δ ≤ 1 → 2 * (z : ℝ) / δ ≤ p →
    ∀ H : Digraph V, H ≤ D → ∀ (Q : Linkage D r) (U : Linkage H p),
      Q.arcGraph ≤ H → AnchoredAt Q A →
        ∃ P : Linkage H p, P.starts = U.starts ∧ P.ends = U.ends ∧
          RelMinimal P Q.arcGraph ∧ heavyReferenceCount P Q δ < intersectionBound z K p δ

/-- The induction step from `t` to `t+1` uses density one half. Only positive
arguments of `L` occur in the route selection and the two constructions below. -/
def RouteThresholds (z K : ℕ) (L : ℕ → ℕ) : Prop :=
  L 1 = 1 ∧ ∀ t : ℕ, 1 ≤ t → ∃ p : ℕ,
    max (4 * z) (2 * L t) ≤ p ∧
    max p (1 + t * intersectionBound z K p (1 / 2)) ≤ L (t + 1)

/-- The `t` input families may intersect each other. Output route `i : Fin t` joins
a start of input `i` to an end of input `i`. All output routes are disjoint in `H`. -/
def DisjointRouteSelection [DecidableEq V] (D : Digraph V) (A : Finset V) (L : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ H : Digraph V, H ≤ D →
    ∀ (n : Fin t → ℕ) (U : (i : Fin t) → Linkage D (n i)),
      (∀ i, L t ≤ n i ∧ (U i).arcGraph ≤ H ∧ AnchoredAt (U i) A) →
        ∃ R : Linkage H t, ∀ i,
          (R.paths i).start ∈ (U i).starts ∧ (R.paths i).finish ∈ (U i).ends

/-- Cycle `i : Fin c` consists of the simple path `C.paths i` and the arc from
its finish to its start. The linkage makes the cycles vertex-disjoint. -/
def TerminalRichCycles [DecidableEq V] {D : Digraph V} {c : ℕ}
    (C : Linkage D c) (A : Finset V) (a : ℕ) : Prop :=
  ∀ i, D.Adj (C.paths i).finish (C.paths i).start ∧
    a ≤ (A ∩ (C.paths i).verts.toFinset).card

/-- With `s` segments on a path through `A`, each segment needs two end blocks of
`p` terminals and `B+1` inner blocks of `a` terminals. -/
def DisjointTerminalCycles [DecidableEq V] (D : Digraph V) (A : Finset V)
    (z K : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ c a : ℕ, 1 ≤ c → 1 ≤ a →
    let δ : ℝ := 1 / (2 * (c : ℝ))
    ∀ p s : ℕ, 2 * (z : ℝ) / δ ≤ p → 2 * L c ≤ p →
      let B := intersectionBound z K p δ
      c + c ^ 2 * B < s → s * (2 * p + (B + 1) * a) ≤ A.card →
        (∃ P : DirPath D, A ⊆ P.verts.toFinset) →
          ∃ C : Linkage D c, TerminalRichCycles C A a

/-- A wall arc is indexed by its ordered pair of endpoints, in traversal order. -/
abbrev WallArc (q : ℕ) :=
  {xy : WallVert q × WallVert q // (CylindricalWall q).Adj xy.1 xy.2}

/-- Each wall vertex has a different carrier among the supplied cycles. Each wall
arc has its own route, meeting the selected carriers only at its attachments.
The subdivision follows the source carrier, then this route, then the target
carrier. An infix of the doubled cycle list can traverse the closing arc. -/
def WallOnCarriers {D : Digraph V} {c : ℕ} (q : ℕ) (C : Linkage D c) : Prop :=
  ∃ (pick : WallVert q ↪ Fin c) (route : WallArc q → DirPath D) (W : WallSubdivision D q),
    (∀ i, W.branch i ∈ (C.paths (pick i)).verts) ∧
    (Pairwise fun e f ↦ (route e).verts.Disjoint (route f).verts) ∧
    ∀ e : WallArc q,
      let R := route e
      let src := (C.paths (pick e.val.1)).verts
      let dst := (C.paths (pick e.val.2)).verts
      R.start ∈ src ∧ R.finish ∈ dst ∧
        (∀ i, R.verts.tail.dropLast.Disjoint (C.paths (pick i)).verts) ∧
        ∃ pre post : List V, (W.arcPath e.property).verts = pre ++ R.verts ++ post ∧
          (pre ++ [R.start]).IsInfix (src ++ src) ∧
          (R.finish :: post).IsInfix (dst ++ dst)

/-- For the wall's actual vertex and arc counts `v,e`, the specified cycle count
and terminal count suffice to select and connect carriers from the given family. -/
def WallFromCycles [DecidableEq V] (D : Digraph V) (A : Finset V)
    (z K : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    let v := Fintype.card (WallVert q)
    let e := Fintype.card (WallArc q)
    let δ : ℝ := 1 / (2 * (v : ℝ))
    ∀ p c : ℕ, 2 * (z : ℝ) / δ ≤ p → 2 * (2 * e + 1) * L e ≤ p →
      v + v ^ 3 * intersectionBound z K p δ < c →
        ∀ C : Linkage D c, TerminalRichCycles C A p → WallOnCarriers q C

end GroupOptimization.BrambleWall
