module

public import GroupOptimization.Statements.FenceClosure
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic

/-!
# From a return linkage to ordered traversals in an alternating fence

All indices are zero based. Tops and bottoms are the actual starts and finishes of the
columns. The ranges of row and column *indices* below are half open. The ranges of
integer residual values, all path clips, and all contact hulls include both ends.
-/

@[expose] public section

namespace GroupOptimization.OrderedReturns

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure
open scoped Classical

universe v

variable {V : Type v} {D : Digraph V} {a c n r s N h g u W : ℕ}

/-- The input linkage uses precisely the last third of the bottoms and the first third
of the tops. Its individual paths may realize any pairing. -/
def FullReturn [DecidableEq V] (F : AlternatingFence D (6*n) (3*n)) (R : Linkage D n) : Prop :=
  R.starts = (Finset.univ.filter fun j : Fin (3*n) ↦ 2*n ≤ j.val).image
      (fun j ↦ (F.cols.paths j).finish) ∧
  R.ends = (Finset.univ.filter fun j : Fin (3*n) ↦ j.val < n).image
      (fun j ↦ (F.cols.paths j).start)

/-- Select entire members, allowing a change of their labels. -/
def Subfamily {l m : ℕ} (P : Linkage D l) (Q : Linkage D m) : Prop :=
  ∃ pick : Fin l ↪ Fin m, ∀ i, P.paths i = Q.paths (pick i)

/-- Count the distinct directed arcs of a linkage outside the given graph. Disjointness
and simplicity make this also the total number of such arc traversals. -/
noncomputable def outsideArcs [Fintype V] (U : Linkage D r) (H : Digraph V) : ℕ :=
  (Finset.univ.filter fun e : V × V ↦ U.arcGraph.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2).card

/-- Reroutings take place inside the fence and the selected members of the original return
linkage. First minimize arcs outside the fence, then arcs outside the columns among ties. -/
def LexMinimum [Fintype V] [DecidableEq V] (F : AlternatingFence D a c)
    (selected U : Linkage D r) : Prop :=
  let G := F.arcGraph ⊔ selected.arcGraph
  let eligible := fun P : Linkage D r ↦
    P.starts = selected.starts ∧ P.ends = selected.ends ∧ P.arcGraph ≤ G
  eligible U ∧ ∀ P, eligible P →
    outsideArcs U F.arcGraph ≤ outsideArcs P F.arcGraph ∧
    (outsideArcs U F.arcGraph = outsideArcs P F.arcGraph →
      outsideArcs U F.cols.arcGraph ≤ outsideArcs P F.cols.arcGraph)

/-- The DirectedPaths residual certificate for this linkage and base graph. The split-vertex
inequalities make time nondecreasing on each return, strictly increasing on arcs outside
the base graph. The same labels determine the exceptional sets at every cutoff. -/
def IsOrdering [Fintype V] [DecidableEq V] (U : Linkage D r) (H : Digraph V)
    (b : V ⊕ V → ℤ) : Prop :=
  IsSCCOrder (residualDigraph U H) b ∧
  (∀ x y, U.arcGraph.Adj x y →
    b (.inl x) ≤ residualTime b x ∧ residualTime b x ≤ b (.inl y) ∧
    b (.inl y) ≤ residualTime b y ∧ (¬ H.Adj x y → residualTime b x < b (.inl y))) ∧
  ∀ z : ℤ, let X := residualCut b z
    X.card ≤ r ∧ (∀ x ∈ X, U.UsesVertex x) ∧
    (∀ i, ((U.paths i).verts.toFinset ∩ X).card ≤ 1) ∧ SublevelIsSuffix H (residualTime b) z X

/-- In increasing order with multiplicities, the lower median is at zero-based position
`(c-1)/2` for a nonempty family. The filter counts mark indices, including ties. -/
def LowerMedian (f : Fin c → ℤ) (m : ℤ) : Prop :=
  2 * (Finset.univ.filter fun j ↦ f j < m).card < c ∧
    c ≤ 2 * (Finset.univ.filter fun j ↦ f j ≤ m).card

/-- Crop every selected row and column to its extreme meetings with the other block.
Both blocks consist of consecutive indices of the original fence. -/
def Rectangle (F : AlternatingFence D a c) (row col height width : ℕ) : Set V :=
  {x | (∃ i : Fin a, i.val ∈ Set.Ico row (row + height) ∧
          x ∈ contactHull (F.rows.paths i) (blockVertices F.cols col width)) ∨
       (∃ j : Fin c, j.val ∈ Set.Ico col (col + width) ∧
          x ∈ contactHull (F.cols.paths j) (blockVertices F.rows row height))}

/-- A clean path misses the exceptional vertices at both cutoffs of every sample. -/
def Clean [Fintype V] {l : ℕ} (b : V ⊕ V → ℤ) (median : Fin l → ℤ)
    (P : DirPath D) : Prop :=
  ∀ i, P.toDirWalk.Avoids (residualCut b (median i)) ∧
    P.toDirWalk.Avoids (residualCut b (median i - 1))

/-- The gap numbered `i` lies between samples `i` and `i+1`. Each gap uses its own row
block and all use the same column block. There are at least `2*r+4` intervening rows on
each side of the rectangle. Gap `2*j` is the `j`-th of the alternate gaps. -/
structure Samples [Fintype V] (F : AlternatingFence D a c) (b : V ⊕ V → ℤ)
    (r N height width : ℕ) where
  sample : Fin (2*N+4) ↪o Fin a
  mark : Fin (2*N+4) → Fin c → V
  onContact : ∀ i j, mark i j ∈ (F.contact (sample i) j).verts
  median : Fin (2*N+4) → ℤ
  isMedian : ∀ i, LowerMedian (fun j ↦ residualTime b (mark i j)) (median i)
  descending : Antitone median
  badRows : (Finset.univ.filter fun i ↦ ¬ Clean b median (F.rows.paths i)).card ≤ 2*(2*N+4)*r
  badCols : (Finset.univ.filter fun j ↦ ¬ Clean b median (F.cols.paths j)).card ≤ 2*(2*N+4)*r
  col : ℕ
  colsFit : col + width ≤ c
  colsClean : ∀ j : Fin c, j.val ∈ Set.Ico col (col + width) → Clean b median (F.cols.paths j)
  row : Fin (2*N+3) → ℕ
  above : ∀ i, (sample i.castSucc).val + 1 + (2*r+4) ≤ row i
  below : ∀ i, row i + height + (2*r+4) ≤ (sample i.succ).val
  rowsClean : ∀ i (j : Fin a), j.val ∈ Set.Ico (row i) (row i + height) →
    Clean b median (F.rows.paths j)
  bounds : ∀ i, Rectangle F (row i) col height width ⊆
    (residualTime b) ⁻¹' Set.Icc (median i.succ) (median i.castSucc)
  alternate : Fin (N+2) → Fin (2*N+3)
  alternateIndex : ∀ j, (alternate j).val = 2*j.val

/-- A location in the original fence indexes the uppermost row and leftmost column. -/
structure BoxIndex where
  row : ℕ
  col : ℕ

/-- An FenceClosure box with `2*s+2` rows above and below. Its first row goes right. -/
def Buffered (box : BoxIndex) (a c s : ℕ) : Prop :=
  box.row % 2 = 0 ∧ 2*s+2 ≤ box.row ∧ box.row + 2*s + (2*s+2) ≤ a ∧ box.col + s ≤ c

/-- The number of full members of the rerouted linkage that miss the entire cropped box. -/
noncomputable def avoiders (F : AlternatingFence D a c) (U : Linkage D r)
    (s : ℕ) (box : BoxIndex) : ℕ :=
  (Finset.univ.filter fun j ↦ ∀ x ∈ (U.paths j).verts, x ∉ CroppedBox F s box.row box.col).card

/-- Exhibit `s` full paths of `U` avoiding this buffered box. FenceClosure gives the grid minor
in their union with the fence. It also lies in the union with the original full linkage `R`. -/
def ClosedBox (F : AlternatingFence D a c) (R : Linkage D n) (U : Linkage D r)
    (k s : ℕ) (box : BoxIndex) : Prop :=
  Buffered box a c s ∧ ∃ avoiding : Linkage D s, Subfamily avoiding U ∧
    (∀ x, avoiding.UsesVertex x → x ∉ CroppedBox F s box.row box.col) ∧
    HasButterflyMinor (F.withReturns fun i ↦ (avoiding.paths i).toDirWalk) (CylindricalGrid k) ∧
    HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k)

variable {height width : ℕ} {bF bJ : V ⊕ V → ℤ} {F : AlternatingFence D a c}

/-- In any constant gap lay out `r+1` boxes side by side. At most `3*s` full returns
enter one of them, leaving enough avoiding paths for FenceClosure. -/
def EqualGap [Fintype V] (S : Samples F bF r N height width) (R : Linkage D n)
    (U : Linkage D r) (k s : ℕ) (i : Fin (2*N+3)) : Prop :=
  ∃ top : ℕ, S.row i ≤ top ∧ top + 2*s ≤ S.row i + height ∧
    S.col + (r+1)*s ≤ S.col + width ∧
    (∀ j : Fin (r+1), Buffered ⟨top, S.col + j.val*s⟩ a c s) ∧
    ∃ j : Fin (r+1), let box := BoxIndex.mk top (S.col + j.val*s)
      r ≤ avoiders F U s box + 3*s ∧ ClosedBox F R U k s box

/-- The first and last alternate gaps are outer gaps. The middle ones have alternate-gap
indices 1 through `N`. Their combined closed time band runs from the lower end of the last
middle gap to the upper end of the first. -/
def middleBand [Fintype V] (S : Samples F bF r N height width) : Set V :=
  (residualTime bF) ⁻¹' Set.Icc (S.median (S.alternate (Fin.last N).castSucc).succ)
    (S.median (S.alternate 1).castSucc)

/-- One entire nonempty intersection with a vertex set, in the original path direction. -/
def IsClip (Q P : DirPath D) (Z : Set V) : Prop :=
  Q.IsSubpath P ∧ ∀ x, x ∈ Q.verts ↔ x ∈ P.verts ∧ x ∈ Z

/-- `s` upper and `s` lower boxes have disjoint row blocks, including three spare clean
rows on each side. One more box lies in a middle gap. All are buffered in the original fence. -/
structure Boxes [Fintype V] (S : Samples F bF r N height width) (s : ℕ) where
  upper : Fin s → BoxIndex
  lower : Fin s → BoxIndex
  middle : BoxIndex
  middleGap : Fin N
  upperFits : ∀ j, let i := S.alternate 0
    S.row i + 3 ≤ (upper j).row ∧ (upper j).row + 2*s + 3 ≤ S.row i + height
  lowerFits : ∀ j, let i := S.alternate (Fin.last (N+1))
    S.row i + 3 ≤ (lower j).row ∧ (lower j).row + 2*s + 3 ≤ S.row i + height
  middleFits : let i := S.alternate middleGap.succ.castSucc
    S.row i ≤ middle.row ∧ middle.row + 2*s ≤ S.row i + height
  separated : ∀ i j, i < j →
    (upper i).row + 2*s + 6 ≤ (upper j).row ∧ (lower i).row + 2*s + 6 ≤ (lower j).row
  fits : ∀ box, ((∃ j, upper j = box) ∨ (∃ j, lower j = box) ∨ middle = box) →
    Buffered box a c s ∧ S.col ≤ box.col ∧ box.col + s ≤ S.col + width

def Boxes.Chosen [Fintype V] {S : Samples F bF r N height width} (B : Boxes S s)
    (box : BoxIndex) : Prop :=
  (∃ j, B.upper j = box) ∨ (∃ j, B.lower j = box) ∨ B.middle = box

/-- Prescribe any ordered lists of distinct paths on both sides. Walk `i` links the actual
finish of its first clip to the actual start of its paired clip. All internal positions are
outside the band. Congestion includes endpoints and counts each walk once. -/
def PairsOutside [DecidableEq V] {l m : ℕ} (G : Digraph V) (Z : Set V) (s : ℕ)
    (P : Linkage D l) (Q : Linkage D m) : Prop :=
  ∀ (fromPath : Fin s ↪ Fin l) (toPath : Fin s ↪ Fin m), ∃ walks : Fin s → DirWalk G,
    (∀ i, (walks i).start = (P.paths (fromPath i)).finish ∧
      (walks i).finish = (Q.paths (toPath i)).start ∧
      ∀ x ∈ (walks i).verts.tail.dropLast, x ∉ Z) ∧ CongestionAtMost walks 3

/-- The selected columns are strictly between the flanks of the common clean run.
Each middle horizontal is the entire row portion between the flanks of its own rectangle. -/
def MiddlePaths [Fintype V] (S : Samples F bF r N height width)
    (A : Linkage D h) (horizontal : Linkage D N) : Prop :=
  (∃ col : Fin h ↪ Fin c, ∀ j, S.col < (col j).val ∧ (col j).val + 1 < S.col + width ∧
    IsClip (A.paths j) (F.cols.paths (col j)) (middleBand S)) ∧
  ∃ row : Fin N → Fin a, ∀ i, let gap := S.alternate i.succ.castSucc
    (row i).val ∈ Set.Ico (S.row gap) (S.row gap + height) ∧
    IsClip (horizontal.paths i) (F.rows.paths (row i))
      (contactHull (F.rows.paths (row i)) (blockVertices F.cols S.col width))

/-- Vertex contacts may have several components. -/
def Meets (P Q : DirPath D) : Prop := ∃ x ∈ P.verts, x ∈ Q.verts

/-- Each traversal meets every longitudinal path. All contacts occur there in the same
traversal order. The reserved paths miss the traversals and the whole inclusive hull on
each longitudinal path, including vertices strictly between contacts. -/
def OrderedSelection (L : Linkage D u) (T : Linkage D W) (M : Linkage D s) : Prop :=
  (∀ j i, Meets (L.paths j) (T.paths i)) ∧
  (∀ j i k, i < k → PrecedesOn (L.paths j) (T.paths i) (T.paths k)) ∧
  ∀ x, M.UsesVertex x →
    ¬ T.UsesVertex x ∧ ∀ j, x ∉ contactHull (L.paths j) {y | T.UsesVertex y}

/-- The thresholds from the traversal selection, for `u` longitudinal paths, `W`
traversals and `s` reserved paths. The sparse pigeonhole records the hit family, its
`u` hits and its `s` reservations. -/
def middleCount (u W s : ℕ) : ℕ :=
  2 * W * (u+s).choose u * (u+s).choose s

def denseDegree (u W s : ℕ) : ℕ := 2*u*(W+s)

def keptCount (u W s : ℕ) : ℕ := denseDegree u W s + (u+s)

def returnCount (u W s : ℕ) : ℕ := keptCount u W s + (2*s+2)*s

/-- The list can lose `2*W*r` columns at interval cuts, or it can supply `W` consecutive
groups of `2*r+1` and `s` further columns. Three entries also rule out uniform equality. -/
def homogeneousLength (r u W s : ℕ) : ℕ :=
  max 3 (max (2*W*r + u) (W*(2*r+1) + s))

/-- A pair-Ramsey threshold for comparison matrices. Only entries with `i < j` are
colored. There are at most `3^(p*p)` colors and the homogeneous sublist has size `H`. -/
def RamseySize (size p H : ℕ) : Prop :=
  ∀ color : Fin size → Fin size → Fin p → Fin p → Ordering,
    ∃ pick : Fin H ↪o Fin size, ∃ pattern : Fin p → Fin p → Ordering,
      ∀ i j, i < j → color (pick i) (pick j) = pattern

/-- A selection of entire paths from a specified set of labels. -/
def SelectedFrom {l m : ℕ} (P : Linkage D l) (Q : Linkage D m) (allowed : Finset (Fin m)) :
    Prop :=
  ∃ pick : Fin l ↪ Fin m, ∀ i, pick i ∈ allowed ∧ P.paths i = Q.paths (pick i)

/-- In a sparse neighborhood take `u+s` columns and as many nonneighbors. Each chosen
traversal is a prefix of a different middle horizontal, stopping at the first hit of its
last new longitudinal path. The reserved whole clips come from the opposite selection. -/
def SparseSelection (A : Linkage D h) (B : Linkage D g) (horizontal : Linkage D N)
    (group : Finset (Fin h)) (neighbors : Finset (Fin g))
    (L : Linkage D u) (T : Linkage D W) (M : Linkage D s) : Prop :=
  ∃ cols : Finset (Fin h), ∃ rets : Finset (Fin g),
    cols ⊆ group ∧ Disjoint rets neighbors ∧ cols.card = u+s ∧ rets.card = u+s ∧
    let colHits := fun i ↦ cols.filter fun j ↦ Meets (T.paths i) (A.paths j)
    let retHits := fun i ↦ rets.filter fun j ↦ Meets (T.paths i) (B.paths j)
    ((SelectedFrom M B rets ∧ ∃ hit ⊆ cols, hit.card = u ∧ SelectedFrom L A hit ∧
        ∀ i, colHits i = hit ∧ (retHits i).card < u) ∨
     (SelectedFrom M A cols ∧ ∃ hit ⊆ rets, hit.card = u ∧ SelectedFrom L B hit ∧
        ∀ i, retHits i = hit ∧ (colHits i).card < u)) ∧
    ∃ pick : Fin W ↪ Fin N, ∀ i,
      (T.paths i).verts.IsPrefix (horizontal.paths (pick i)).verts ∧
      ∃ j, (T.paths i).finish ∈ (L.paths j).verts ∧
        (T.paths i).verts.dropLast.Disjoint (L.paths j).verts

/-- In the dense neighborhood, color a pair of distinct columns by all ordered comparisons
of minimum column-order times. On the homogeneous list every increasing pair of positions
gives the same comparison matrix. Orient the list so that half the returns have increasing
minima. `lo` and `hi` are their actual first and last values on the list. -/
structure RamseyList (A : Linkage D h) (B : Linkage D g) (bJ : V ⊕ V → ℤ)
    (group : Finset (Fin h)) (neighbors : Finset (Fin g)) (r u W s : ℕ) where
  col : Fin (homogeneousLength r u W s) ↪ Fin h
  ret : Fin (denseDegree u W s) ↪ Fin g
  inGroup : ∀ j, col j ∈ group
  neighbor : ∀ i, ret i ∈ neighbors
  value : Fin (denseDegree u W s) → Fin (homogeneousLength r u W s) → ℤ
  minimum : ∀ i j, IsLeast
    (residualTime bJ '' {x | x ∈ (B.paths (ret i)).verts ∧ x ∈ (A.paths (col j)).verts})
    (value i j)
  distinct : ∀ i, Function.Injective (value i)
  homogeneous : ∀ j l j' l', j < l → j' < l' → ∀ i i',
    compare (value i j) (value i' l) = compare (value i j') (value i' l')
  increasing : Fin (u*(W+s)) ↪ Fin (denseDegree u W s)
  ordered : ∀ i, StrictMono (value (increasing i))
  lo : Fin (u*(W+s)) → ℤ
  hi : Fin (u*(W+s)) → ℤ
  extremes : ∀ i, IsLeast (Set.range (value (increasing i))) (lo i) ∧
    IsGreatest (Set.range (value (increasing i))) (hi i)

/-- Both suffix cuts of the inclusive interval `[lo,hi]` are usable on this column clip. -/
def GoodAt [Fintype V] (P : DirPath D) (b : V ⊕ V → ℤ) (lo hi : ℤ) : Prop :=
  P.toDirWalk.Avoids (residualCut b (lo-1)) ∧ P.toDirWalk.Avoids (residualCut b hi)

variable {A : Linkage D h} {B : Linkage D g} {group : Finset (Fin h)} {neighbors : Finset (Fin g)}

/-- Disjoint closed intervals are indexed from low to high. The traversals are the first
`W` interval clips of returns, presented in reverse order down the longitudinal columns.
The last `s` returns are kept whole. -/
def DisjointIntervals [Fintype V] (Q : RamseyList A B bJ group neighbors r u W s)
    (L : Linkage D u) (T : Linkage D W) (M : Linkage D s) : Prop :=
  ∃ pick : Fin (W+s) ↪ Fin (u*(W+s)), (∀ i j, i < j → Q.hi (pick i) < Q.lo (pick j)) ∧
    (∃ keep : Fin u ↪ Fin (homogeneousLength r u W s), ∀ j,
      L.paths j = A.paths (Q.col (keep j)) ∧
      ∀ i : Fin W, let t := pick (i.castAdd s)
        GoodAt (L.paths j) bJ (Q.lo t) (Q.hi t)) ∧
    (∀ i : Fin W, let t := pick (i.castAdd s)
      IsClip (T.paths i.rev) (B.paths (Q.ret (Q.increasing t)))
        ((residualTime bJ) ⁻¹' Set.Icc (Q.lo t) (Q.hi t))) ∧
    ∀ j : Fin s, M.paths j = B.paths (Q.ret (Q.increasing (pick (j.natAdd W))))

/-- Intervals through a common point supply the longitudinal returns. Their minima on each
listed column all precede those on each later column in value. Each traversal is the clip of
one good column in its group of `2*r+1`, at the extrema of that group's minima. The reserved
whole columns lie after the last group. -/
def CommonPoint [Fintype V] (Q : RamseyList A B bJ group neighbors r u W s)
    (L : Linkage D u) (T : Linkage D W) (M : Linkage D s) : Prop :=
  ∃ keep : Fin u ↪ Fin (u*(W+s)), ∃ point : ℤ,
    (∀ i, point ∈ Set.Icc (Q.lo (keep i)) (Q.hi (keep i)) ∧
      L.paths i = B.paths (Q.ret (Q.increasing (keep i)))) ∧
    (∀ j l, j < l → ∀ i i',
      Q.value (Q.increasing (keep i)) j < Q.value (Q.increasing (keep i')) l) ∧
    ∃ cols : Fin (W+s) ↪ Fin (homogeneousLength r u W s),
      (∀ i : Fin W, let block := Set.Ico (i.val*(2*r+1)) ((i.val+1)*(2*r+1))
        let j := cols (i.castAdd s)
        let values : Set ℤ := {z | ∃ (t : Fin u) (l : Fin (homogeneousLength r u W s)),
          l.val ∈ block ∧ Q.value (Q.increasing (keep t)) l = z}
        j.val ∈ block ∧ ∃ lo hi, IsLeast values lo ∧ IsGreatest values hi ∧
          GoodAt (A.paths (Q.col j)) bJ lo hi ∧
          IsClip (T.paths i) (A.paths (Q.col j)) ((residualTime bJ) ⁻¹' Set.Icc lo hi)) ∧
      ∀ j : Fin s, let l := cols (j.natAdd W)
        W*(2*r+1) ≤ l.val ∧ M.paths j = A.paths (Q.col l)

/-- Group columns by their exact neighborhoods among the clipped returns. The case split is
on the degree of the chosen group. Both cases produce the same ordered-hull interface. -/
def TraversalSelection [Fintype V] (G : Digraph V) (Z : Set V)
    (A : Linkage D h) (B : Linkage D g) (horizontal : Linkage D N)
    (bJ : V ⊕ V → ℤ) (r u W s size : ℕ) : Prop :=
  ∃ group : Finset (Fin h), ∃ neighbors : Finset (Fin g),
    size ≤ group.card ∧
    (∀ j ∈ group, ∀ i, i ∈ neighbors ↔ Meets (A.paths j) (B.paths i)) ∧
    ∃ (L : Linkage D u) (T : Linkage D W) (M : Linkage D s), OrderedSelection L T M ∧
      ((Subfamily L A ∧ Subfamily M B) ∨ (Subfamily L B ∧ Subfamily M A)) ∧
      T.arcGraph ≤ G ∧ (∀ x, T.UsesVertex x → x ∈ Z) ∧
      ((neighbors.card < denseDegree u W s ∧ SparseSelection A B horizontal group neighbors L T M) ∨
       (denseDegree u W s ≤ neighbors.card ∧
        ∃ Q : RamseyList A B bJ group neighbors r u W s,
          DisjointIntervals Q L T M ∨ CommonPoint Q L T M))

/-- If no chosen box closes by avoidance, at most `(2*s+1)*(s-1)` full returns fail to
visit all the boxes. Clip `g` common visitors to the same band as the columns. The outer
connections are two separate congestion-three families. Their ambient graph uses only
fence and rerouted linkage arcs. -/
def StrictGaps [Fintype V] [DecidableEq V] (S : Samples F bF r N height width)
    (R : Linkage D n) (U : Linkage D r) (bJ : V ⊕ V → ℤ) (k s h g u W size : ℕ) : Prop :=
  ∃ (A : Linkage D h) (horizontal : Linkage D N), MiddlePaths S A horizontal ∧
    (∀ j i, Meets (A.paths j) (horizontal.paths i)) ∧
    (∀ j i l, i < l → PrecedesOn (A.paths j) (horizontal.paths i) (horizontal.paths l)) ∧
    ∃ boxes : Boxes S s,
      (∃ box, boxes.Chosen box ∧ ClosedBox F R U k s box) ∨
      ((∀ box, boxes.Chosen box → avoiders F U s box < s) ∧
       let visits := fun i : Fin r ↦ ∀ box, boxes.Chosen box →
         ∃ x ∈ (U.paths i).verts, x ∈ CroppedBox F s box.row box.col
       (Finset.univ.filter fun i ↦ ¬ visits i).card ≤ (2*s+1)*(s-1) ∧
       ∃ (pick : Fin g ↪ Fin r) (B : Linkage D g),
         (∀ j, visits (pick j) ∧ IsClip (B.paths j) (U.paths (pick j)) (middleBand S)) ∧
         (∀ j i l, i < l → PrecedesOn (B.paths j) (horizontal.paths l) (horizontal.paths i)) ∧
         PairsOutside (F.arcGraph ⊔ U.arcGraph) (middleBand S) s A B ∧
         PairsOutside (F.arcGraph ⊔ U.arcGraph) (middleBand S) s B A ∧
         TraversalSelection (F.arcGraph ⊔ U.arcGraph) (middleBand S) A B horizontal bJ r u W s size)

/-- The FenceClosure exterior-walk clause at a *particular* size. LinkedFence must be able to use it at
the very size of the reservations and pairings furnished by OrderedReturns. -/
def ExteriorClosure (k s : ℕ) : Prop :=
  ∀ (V : Type v) [Fintype V] [DecidableEq V] (D : Digraph V)
    (F : AlternatingFence D (2*s) s) (walks : Fin s → DirWalk D),
    ExteriorReturns F walks → CongestionAtMost walks 9 →
    HasButterflyMinor (F.withReturns walks) (CylindricalGrid k)

end GroupOptimization.OrderedReturns
