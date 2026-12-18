module

public import GroupOptimization.Statements.OrderedReturns

/-!
# A cylindrical grid in a well-linked alternating fence with one return linkage

In the ordered-traversal case of OrderedReturns, the construction applies GridRows to the inclusive
contact hulls and the traversals. A staircase in the resulting square of side `(s+1)^2`
gives a fence with `2*s` rows and `s` columns. Its columns start at hull starts and
finish at hull finishes. Each exterior walk follows a longitudinal suffix, an outer
pairing walk, a reserved path, the opposite outer pairing walk and a longitudinal
prefix. The five congestion bounds are 1, 3, 1, 3 and 1, so the walks give the FenceClosure
closure at congestion 9. Both this case and OrderedReturns's box closure give the minor inside
the original fence and the same full return linkage.
-/

@[expose] public section

namespace GroupOptimization.LinkedFence

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure GroupOptimization.OrderedReturns

universe u

variable {V : Type u} {D G : Digraph V} {a c n p q s w : ℕ}

/-- Select distinct paths and take each one's entire directed clip in the band `Z`. -/
def ClipsFrom (P : Linkage D p) (Q : Linkage D q) (Z : Set V) : Prop :=
  ∃ pick : Fin p ↪ Fin q, ∀ i, IsClip (P.paths i) (Q.paths (pick i)) Z

/-- The walks realizing one prescribed pairing from OrderedReturns's `PairsOutside`.
Only the internal positions have to avoid the band. Congestion counts the ends too. -/
def OuterPairing [DecidableEq V] (Z : Set V) (fromVertex toVertex : Fin s → V)
    (walks : Fin s → DirWalk G) : Prop :=
  (∀ i, (walks i).start = fromVertex i ∧ (walks i).finish = toVertex i ∧
    ∀ x ∈ (walks i).verts.tail.dropLast, x ∉ Z) ∧ CongestionAtMost walks 3

/-- Walk `i` leaves bottom `i`, uses reserved path `i`, and returns to top `dest i`.
The suffix and prefix include the inherited hull ends. Each join drops the duplicated
endpoint, so even a one-vertex piece contributes the intended vertex list. -/
def RoutedReturns [DecidableEq V] (G : Digraph V) (Z : Set V) (L : Linkage D p)
    (M : Linkage D s) (E : AlternatingFence D (2*s) s) (bottom top : Fin s ↪ Fin p)
    (walks : Fin s → DirWalk D) : Prop :=
  ∃ dest : Equiv.Perm (Fin s), ∃ suffixPath prefixPath : Fin s → DirPath D,
    ∃ toM fromM : Fin s → DirWalk G,
      (∀ i, (suffixPath i).verts.IsSuffix (L.paths (bottom i)).verts ∧
        (suffixPath i).start = (E.cols.paths i).finish ∧
        (prefixPath i).verts.IsPrefix (L.paths (top (dest i))).verts ∧
        (prefixPath i).finish = (E.cols.paths (dest i)).start ∧
        (walks i).verts = (suffixPath i).verts ++ (toM i).verts.tail ++
          (M.paths i).verts.tail ++ (fromM i).verts.tail ++ (prefixPath i).verts.tail) ∧
      OuterPairing Z (fun i ↦ (L.paths (bottom i)).finish) (fun i ↦ (M.paths i).start) toM ∧
      OuterPairing Z (fun i ↦ (M.paths i).finish) (fun i ↦ (L.paths (top (dest i))).start) fromM ∧
      CongestionAtMost (fun i ↦ (suffixPath i).toDirWalk) 1 ∧
      CongestionAtMost (fun i ↦ (M.paths i).toDirWalk) 1 ∧
      CongestionAtMost (fun i ↦ (prefixPath i).toDirWalk) 1 ∧
      ExteriorReturns E walks ∧ CongestionAtMost walks 9

/-- Hull `j` runs from the first through the last traversal contact on longitudinal
path `j`. Every vertex and arc of the smaller fence belongs to these hulls or the
traversals. Its column starts and finishes select hulls independently. -/
def OrderedClosure [DecidableEq V] (G : Digraph V) (Z : Set V) (L : Linkage D p)
    (T : Linkage D w) (M : Linkage D s) (k : ℕ) : Prop :=
  ∃ hull : Linkage D p, (∀ j, IsClip (hull.paths j) (L.paths j)
      (contactHull (L.paths j) {x | T.UsesVertex x})) ∧
    ∃ E : AlternatingFence D (2*s) s,
      E.arcGraph ≤ hull.arcGraph ⊔ T.arcGraph ∧
      (∀ x, E.UsesVertex x → hull.UsesVertex x ∨ T.UsesVertex x) ∧
      ∃ bottom top : Fin s ↪ Fin p,
        (∀ j, (E.cols.paths j).finish = (hull.paths (bottom j)).finish ∧
          (E.cols.paths j).start = (hull.paths (top j)).start) ∧
        ∃ walks : Fin s → DirWalk D, RoutedReturns G Z L M E bottom top walks ∧
          HasButterflyMinor (E.withReturns walks) (CylindricalGrid k)

/-- Equal adjacent sample medians close a box in their gap. For strictly decreasing
medians, either one of the chosen boxes closes or fewer than `s` rerouted paths avoid
each chosen box. In the latter case the longitudinal and reserved clips in the middle
band come from the original columns and the rerouted linkage, in either order. -/
def ClosureCases [Fintype V] [DecidableEq V] (F : AlternatingFence D a c) (R : Linkage D n)
    (k s p w : ℕ) : Prop :=
  let r := returnCount p w s
  ∃ selected U : Linkage D r, Subfamily selected R ∧ LexMinimum F selected U ∧
    ∃ (b : V ⊕ V → ℤ) (height width : ℕ) (S : Samples F b r (middleCount p w s) height width),
      IsOrdering U F.arcGraph b ∧
      ((∃ i, S.median i.castSucc = S.median i.succ ∧ EqualGap S R U k s i) ∨
       (StrictAnti S.median ∧ ∃ boxes : Boxes S s,
        (∃ box, boxes.Chosen box ∧ ClosedBox F R U k s box) ∨
        ((∀ box, boxes.Chosen box → avoiders F U s box < s) ∧
         let Z := middleBand S
         let G := F.arcGraph ⊔ U.arcGraph
         ∃ (L : Linkage D p) (T : Linkage D w) (M : Linkage D s),
           OrderedSelection L T M ∧
           ((ClipsFrom L F.cols Z ∧ ClipsFrom M U Z) ∨ (ClipsFrom L U Z ∧ ClipsFrom M F.cols Z)) ∧
           T.arcGraph ≤ G ∧ (∀ x, T.UsesVertex x → x ∈ Z) ∧ OrderedClosure G Z L T M k)))

end GroupOptimization.LinkedFence
