import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.LinkageData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs

section

variable {V E : Type} [Fintype V] [Fintype E] {D : GainMultidigraph V E Unit}
  {r s u v w l p W : ℕ}

/-- Lemma C.1 (Closing a path). The union of a long, wide path of well-linked sets
and the given return linkage contains a cycle of length ℓ and width w. A fixed-height
tower bounds all three computable parameters. -/
theorem closingPath :
    ∃ (r W p : ℕ × ℕ → ℕ) (h : ℕ), Computable r ∧ Computable W ∧ Computable p ∧
      ∀ w l : ℕ, 2 ≤ w → 2 ≤ l →
      let i := (w,l)
      r i ≤ W i ∧ max (W i) (p i) ≤ Elementary.tower h (w*l) ∧
      0 < p i ∧ 0 < r i ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (D : GainMultidigraph V E Unit)
        (P : Chain D (W i) (p i) false) (R : ArcLinkage D (r i)),
        R.starts ⊆ P.last → R.ends ⊆ P.first →
        HasCycle D (P.graph.join (track R)) w l := by
  sorry

/-- Ordered paths before Claim C.A. A consecutive subpath may be a single vertex. -/
def Segment (x y : ArcPath D) :=
  x.toWalk.verts <:+: y.toWalk.verts ∧ x.arcs <:+: y.arcs

/-- Ordered paths before Claim C.A. The index of x in the line's vertex sequence. -/
def position (P : ArcPath D) (x : V) := P.toWalk.verts.idxOf x

/-- Claim C.A. Along each line the visits by the successive paths are strictly ordered. -/
def Visits (L : ArcLinkage D u) (T : ArcLinkage D v) :=
  ∀ i, let P := L.path i
       (∀ j, ∃ x ∈ P.toWalk.verts, x ∈ (T.path j).toWalk.verts) ∧
       ∀ j k, j < k → ∀ x ∈ P.toWalk.verts, ∀ y ∈ P.toWalk.verts,
         x ∈ (T.path j).toWalk.verts → y ∈ (T.path k).toWalk.verts → position P x < position P y

/-- Claim C.A. Cut each line at its first and last contacts. -/
def Hulls (L : ArcLinkage D u) (T : ArcLinkage D v) (H : ArcLinkage D u) :=
  ∀ i, Segment (H.path i) (L.path i) ∧ T.UsesVertex (H.path i).start ∧
    T.UsesVertex (H.path i).finish ∧
    ∀ x ∈ (L.path i).toWalk.verts, T.UsesVertex x → x ∈ (H.path i).toWalk.verts

/-- Equation (C.1). The number of lines for width s and length ℓ. -/
def lineCount (s l : ℕ) := s*(l+1)

/-- Equation (C.1). The required number of ordered paths. -/
def orderedCount (s l : ℕ) := l*((s-1)*lineCount s l+1)

/-- Claim C.A (First visits). In the proof of Lemma C.1 the hulls and ordered paths
of (C.1) contain a path of ℓ well-linked sets of width s. Its extreme terminal sets
come from disjoint collections of hulls. -/
theorem firstVisits :
    ∀ s l : ℕ, 1 ≤ s → 2 ≤ l →
      let u := lineCount s l
      let v := orderedCount s l
      ∀ (L H : ArcLinkage D u) (T : ArcLinkage D v), Visits L T → Hulls L T H →
        ∃ P : Chain D s l false, P.graph.inside ((track H).join (track T)) ∧
          P.first ⊆ H.starts ∧ P.last ⊆ H.ends ∧
          ∀ i, (H.path i).start ∈ P.first → (H.path i).finish ∉ P.last := by
  sorry

/-- Claim C.B. All arcs of the linkage outside the reference graph are indispensable
in the union for the same terminal sets. -/
def Needed (F : Region V E) (R : ArcLinkage D r) :=
  ∀ T : ArcLinkage D r, T.starts = R.starts → T.ends = R.ends →
    (track T).inside (F.join (track R)) → (track R).edges \ F.edges ⊆ (track T).edges

/-- Equation (C.2). The suffix condition is equivalent to closure along each surviving arc. -/
def ResidualOrder (F : Region V E) (R : ArcLinkage D r) (d : V → ℤ) (X : ℤ → Finset V) :=
  (∀ a ∈ (track R).edges, d (D.tail a) ≤ d (D.head a) ∧
    (a ∉ F.edges → d (D.tail a) < d (D.head a))) ∧
  ∀ b, (X b).card ≤ r ∧ ∀ a ∈ F.edges, D.tail a ∉ X b → D.head a ∉ X b →
    d (D.tail a) ≤ b → d (D.head a) ≤ b

/-- Claim C.B (Residual order). Assume the reference subgraph and indispensable arcs
of Lemma C.1. The order increases strictly on indispensable arcs. At every cutoff,
after at most r exceptional vertices, the part at or below the cutoff is a suffix
on every surviving path in the reference subgraph. -/
theorem residualOrder :
    ∀ (F : Region V E) (R : ArcLinkage D r), F.Subgraph D → Needed F R →
      ∃ d X, ResidualOrder F R d X := by
  sorry

/-- Lemma C.2. Take subpaths of distinct members. -/
def SectionsOf (A : ArcLinkage D u) (B : ArcLinkage D v) :=
  ∃ f : Fin u ↪ Fin v, ∀ i, Segment (A.path i) (B.path (f i))

/-- Lemma C.2. Select whole paths, without shortening. -/
def Selected (A : ArcLinkage D u) (B : ArcLinkage D v) :=
  ∃ f : Fin u ↪ Fin v, ∀ i, A.path i = B.path (f i)

/-- Lemma C.2. Take whole lines from A, possibly shortened ordered paths from B,
and whole spare paths from B. -/
def Intersections {i j : ℕ} (A : ArcLinkage D i) (B : ArcLinkage D j) (u v s : ℕ) :=
  ∃ (L H : ArcLinkage D u) (T : ArcLinkage D v) (S : ArcLinkage D s),
    Selected L A ∧ SectionsOf T B ∧ Selected S B ∧ Visits L T ∧ Hulls L T H ∧
      Disjoint (track S).nodes ((track T).nodes ∪ (track H).nodes)

namespace OrderedIntersections

/-- Lemma C.2. For (u,v,s), take z = u(v+s) subpaths from the first linkage. -/
def z (a : ℕ × ℕ × ℕ) :=
  let (u, v, s) := a
  u * (v + s)

/-- Lemma C.2. The number D of rounds in the ordered-intersection argument. -/
def rounds (a : ℕ × ℕ × ℕ) :=
  let (u, v, s) := a
  2 ^ z (u, v, s) * (v + s)

/-- Lemma C.2. The other linkage supplies K times the number of return paths. -/
def K (a : ℕ × ℕ × ℕ) :=
  let (u, v, s) := a
  let z := z (u, v, s)
  let D := rounds (u, v, s)
  (z + 3) * D + u * D ^ z

end OrderedIntersections

open OrderedIntersections in
/-- Lemma C.2 (Ordered intersections). Assume each arc of the return linkage R outside
the reference family F is indispensable relative to F. The explicit computable z and K
above have elementary bounds. For intersecting subpaths on distinct carriers, these
sizes suffice in one of the two orientations, A then B or B then A, to give u lines,
v ordered paths and s spare paths missing the ordered paths and the hulls. -/
theorem orderedIntersections :
    ∃ h : ℕ, Computable z ∧ Computable K ∧
      ∀ u v s : ℕ, 1 ≤ u → 1 ≤ v → 1 ≤ s →
        let i := (u,v,s)
        0 < z i ∧ 0 < K i ∧ max (z i) (K i) ≤ Elementary.tower h (u+v+s) ∧
        ∀ (V E : Type) [Fintype V] [Fintype E] (D : GainMultidigraph V E Unit)
          (r f : ℕ) (R : ArcLinkage D r) (F : ArcLinkage D f)
          (A : ArcLinkage D (z i)) (B : ArcLinkage D (K i*r)),
          Needed (track F) R → SectionsOf A R → SectionsOf B F →
          (∀ a b, ∃ x ∈ (A.path a).toWalk.verts, x ∈ (B.path b).toWalk.verts) →
          Intersections A B u v s ∨ Intersections B A u v s := by
  sorry

end

/-- Claims C.C and C.D. Only the requested width w and length ℓ are independent.
The proof of Lemma C.1 determines all subsequent sizes. -/
structure ClosingSizes where
  w : ℕ
  l : ℕ
  width : 2 ≤ w
  length : 2 ≤ l

namespace ClosingSizes

variable (a : ClosingSizes)

/-- Equation (C.1) at s = w. Number of lines. -/
def u := lineCount a.w a.l

/-- Equation (C.1) at s = w. Number of ordered paths. -/
def v := orderedCount a.w a.l

/-- Claim C.D. Carriers for the lines and the spare paths. -/
def b := a.u + a.w

/-- Lemma C.2. Number of contacts at the chosen parameters. -/
def z := OrderedIntersections.z (a.u,a.v,a.w)

/-- Lemma C.2. Multiplier for the second family of paths. -/
def K := OrderedIntersections.K (a.u,a.v,a.w)

/-- Claim C.D. Number of middle blocks. -/
def n := 2*a.v*Nat.choose a.b a.u*Nat.choose a.b a.w

/-- Claim C.C. Include w outer blocks at each end. -/
def η := a.n + 2*a.w

/-- Claim C.C. Returns common to all the block centers. -/
def g := a.z + a.b

/-- Claim C.C. Initial return linkage size. -/
def r := a.g + 3*a.w*a.η

/-- Claim C.D. Width needed for the surviving through paths. -/
def W := 2*a.r + 2^a.g*max a.b (a.K*a.r)

/-- Claim C.C. Count the extreme samples and the gaps between successive samples. -/
def p := 2*a.η + (2*a.η-1)*((2*a.r+1)*((a.r+1)*(a.u+4)+4))

end ClosingSizes

variable {V E : Type} [Fintype V] [Fintype E] {D : GainMultidigraph V E Unit}
  {r s u v w l p W : ℕ}

/-- Claims C.C and C.D. Vertex-trimmed clusters with joining paths absorbed, through paths J and
rerouted returns R, indispensable relative to both reference graphs. -/
structure Closing (D : GainMultidigraph V E Unit) (a : ClosingSizes) where
  P : Chain D a.W a.p false
  R : ArcLinkage D a.r
  J : ArcLinkage D a.W
  d : V → ℤ
  X : ℤ → Finset V
  trimmed : P.VertexTrimmed
  short : ∀ i L, P.join i = some L → ∀ j, (L.path j).arcs.length = 1
  forward : (track J).inside P.graph ∧ J.starts = P.first ∧ J.ends = P.last
  back : R.starts ⊆ P.last ∧ R.ends ⊆ P.first
  needed : Needed P.graph R ∧ Needed (track J) R
  order : ResidualOrder P.graph R d X

variable {a : ClosingSizes}

/-- Claim C.C. Block i runs from cluster f i through f i + u + 3 inclusive.
Margin two selects its central u clusters, from f i + 2 through f i + u + 1. -/
def Block (C : Closing D a) (f : Fin a.η → ℕ) (i : Fin a.η) (margin : ℕ) :=
  {x | ∃ j : Fin a.p, f i + margin ≤ j.val ∧ j.val + margin < f i + a.u + 4 ∧
    x ∈ (C.P.cluster j).part.nodes}

/-- Claim C.C. The block ranges decrease strictly, and the same g returns hit all centers. -/
def Opposite (C : Closing D a) (f : Fin a.η → ℕ) (g : Fin a.g ↪ Fin a.r) :=
  (∀ i, f i + a.u + 4 ≤ a.p) ∧
  (∀ i j, i < j → f i + a.u + 4 ≤ f j ∧
    ∀ x ∈ Block C f i 0, ∀ y ∈ Block C f j 0, C.d y < C.d x) ∧
  ∀ i j, ∃ x ∈ Block C f i 2, x ∈ (C.R.path (g j)).toWalk.verts

/-- Claim C.C (Opposite orders). Under the sample sizes, trimming and residual orders
in the proof of Lemma C.1 either the union contains the desired cycle or η blocks
of u + 4 consecutive clusters have strictly descending order ranges, with the same g returns
meeting the central u clusters in each group. -/
theorem oppositeOrders :
    ∀ C : Closing D a,
      HasCycle D (C.P.graph.join (track C.R)) a.w a.l ∨ ∃ f g, Opposite C f g := by
  sorry

/-- Claim C.D. Each selected subpath is a segment of a distinct allowed carrier.
Its vertices are precisely the vertices of the carrier in Y. -/
def Slices {m : ℕ} (Y : Set V) (L : ArcLinkage D m) (T : ArcLinkage D r) (ok : Fin r → Prop) :=
  ∃ f : Fin m ↪ Fin r, ∀ i, ok (f i) ∧ Segment (L.path i) (T.path (f i)) ∧
    ∀ x, x ∈ (L.path i).toWalk.verts ↔ (x ∈ Y ∧ x ∈ (T.path (f i)).toWalk.verts)

/-- Claim C.D. The n middle blocks omit w outer blocks on each side. -/
def middleBlocks (C : Closing D a) (f : Fin a.η → ℕ) :=
  {x | ∃ i : Fin a.η, a.w ≤ i.val ∧ i.val < a.w+a.n ∧ x ∈ Block C f i 0}

/-- Claim C.D. The vertices in the closed order interval spanning the middle blocks. -/
def Closing.Y (C : Closing D a) (lo hi : ℤ) := {x | lo ≤ C.d x ∧ C.d x ≤ hi}

/-- Claim C.D. Retain the common returns of Claim C.C, restricted to Y by Slices. -/
def retainedReturns (g : Fin a.g ↪ Fin a.r) (i : Fin a.r) := i ∈ Set.range g

/-- Claim C.D. Through paths missing the two exceptional sets survive. -/
def survivingForward (C : Closing D a) (lo hi : ℤ) (i : Fin a.W) :=
  (C.J.path i).toWalk.Avoids (C.X (lo-1) ∪ C.X hi)

/-- Claim C.D (Choosing the lines). With the opposite blocks from Claim C.C, restrict
returns and surviving through paths to the smallest interval containing the middle blocks.
Inside Y one family supplies u lines, the other w spare paths missing both the hulls
and v disjoint ordered paths that visit every line. -/
theorem choosingLines :
    ∀ (C : Closing D a) f g, Opposite C f g →
      let middle := middleBlocks C f
      ∀ lo hi, IsLeast (C.d '' middle) lo → IsGreatest (C.d '' middle) hi →
        let Y := C.Y lo hi
        let returns := retainedReturns (a := a) g
        let forward := survivingForward C lo hi
        ∃ (L H : ArcLinkage D a.u) (S : ArcLinkage D a.w) (T : ArcLinkage D a.v),
          ((Slices Y L C.R returns ∧ Slices Y S C.J forward) ∨
           (Slices Y L C.J forward ∧ Slices Y S C.R returns)) ∧
          (track T).nodes ⊆ Y ∧ (track T).inside (C.P.graph.join (track C.R)) ∧
          Visits L T ∧ Hulls L T H ∧
          Disjoint (track S).nodes ((track T).nodes ∪ (track H).nodes) := by
  sorry

end GroupOptimization.GroupConstrainedIP
