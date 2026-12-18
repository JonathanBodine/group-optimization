module

public import GroupOptimization.Statements.LinkageWall
public import GroupOptimization.Statements.GainGraphs
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

noncomputable section

namespace GroupOptimization.WallAccess

open GroupOptimization.GainGraphs
open scoped Classical BigOperators

universe u v z

variable {V E G : Type*} {D : GainMultidigraph V E G} {w : ℕ}

/-- Restrict the arcs, retaining all vertices and the original gains. -/
def onArcs (D : GainMultidigraph V E G) (S : Finset E) : GainMultidigraph V S G where
  tail e := D.tail e.val
  head e := D.head e.val
  gain e := D.gain e.val

abbrev Col (w : ℕ) := Fin (2 * w)
abbrev Cell (w : ℕ) := Fin w × Col w
abbrev Nail (w : ℕ) := Cell w × Bool
abbrev RowGap (w : ℕ) := {r : Fin w // r.val + 1 < w}

/-- The two rows of an inter-ring gap are indexed by its smaller row. -/
def nextRow (r : RowGap w) : Fin w := ⟨r.val.val + 1, r.property⟩

def nextCol (j : Col w) : Col w := finRotate (2 * w) j

def downward (j : Col w) : Bool := decide (j.val % 2 = 0)

/-- Each segment is one entire subdivided path. The clockwise segment is
indexed by its starting column, including at the wraparound. -/
inductive Segment (w : ℕ)
  | split (r : Fin w) (j : Col w)
  | ring (r : Fin w) (j : Col w)
  | spoke (r : RowGap w) (j : Col w)

def Segment.cell : Segment w → Cell w
  | .split r j | .ring r j => (r, j)
  | .spoke r j => (r.val, j)

/-- `false` is the incoming nail and `true` the outgoing nail. -/
def Segment.ends : Segment w → Nail w × Nail w
  | .split r j => (((r, j), false), ((r, j), true))
  | .ring r j => (((r, j), true), ((r, nextCol j), false))
  | .spoke r j =>
    let lo := r.val
    let hi := nextRow r
    if downward j then (((lo, j), true), ((hi, j), false))
    else (((hi, j), true), ((lo, j), false))

/-- Only path ends can meet, and those meetings are at the indexed nails.
The first and last rows of the crop still have their split paths. -/
structure InteriorWall (D : GainMultidigraph V E G) (w : ℕ) where
  nail : Nail w ↪ V
  path : Segment w → ArcPath D
  ends : ∀ s, (path s).start = nail s.ends.1 ∧ (path s).finish = nail s.ends.2
  positive : ∀ s, (path s).arcs ≠ []
  avoidsNails : ∀ s n, nail n ∉ (path s).toWalk.verts.tail.dropLast
  interiors : Pairwise fun s t ↦
    (path s).toWalk.verts.tail.dropLast.Disjoint (path t).toWalk.verts.tail.dropLast

/-- Rows of the zone with start `b` and height `n` are in `[b,b + n)`. -/
def inRows (b n r : ℕ) : Prop := b ≤ r ∧ r < b + n

/-- An inter-ring gap belongs to the band exactly when both its rows do. -/
def Segment.inBand (b n : ℕ) : Segment w → Prop
  | .split r _ | .ring r _ => inRows b n r.val
  | .spoke r _ => inRows b n r.val.val ∧ inRows b n (nextRow r).val

def bandArcs [Fintype E] (W : InteriorWall D w) (b n : ℕ) : Finset E :=
  Finset.univ.filter fun e ↦ ∃ s, s.inBand b n ∧ e ∈ (W.path s).arcs

abbrev wallArcs [Fintype E] (W : InteriorWall D w) := bandArcs W 0 w

/-- Tags 0 and 1 are singleton nails. Tags 2, 3 and 4 are the interiors
of split, clockwise and inter-ring paths. Empty interiors are allowed,
and the last row has no inter-ring gap indexed there. -/
abbrev Atom (w : ℕ) := Cell w × Fin 5

def Segment.atom (s : Segment w) : Atom w :=
  (s.cell, match s with | .split .. => 2 | .ring .. => 3 | .spoke .. => 4)

def inAtom (W : InteriorWall D w) (x : V) (a : Atom w) : Prop :=
  (a.2 = 0 ∧ x = W.nail (a.1, false)) ∨ (a.2 = 1 ∧ x = W.nail (a.1, true)) ∨
  ∃ s, s.atom = a ∧ x ∈ (W.path s).toWalk.verts.tail.dropLast

/-- Select the first nail on each chosen spoke in the zone for entries
and the last nail for exits. Even spokes enter at row `b`. Odd spokes
enter at row `b + n - 1`. A one-ring zone still has separate nails. -/
def ports [Fintype V] (W : InteriorWall D w) (b n : ℕ) (exitPort : Bool)
    (cols : Finset (Col w)) : Finset V :=
  Finset.univ.filter fun x ↦ ∃ r : Fin w, ∃ j ∈ cols,
    r.val = (if downward j = exitPort then b + n - 1 else b) ∧
    x = W.nail ((r, j), exitPort)

def ZoneRouting [Fintype V] [Fintype E] (W : InteriorWall D w) : Prop :=
  ∀ b n : ℕ, 0 < n → b + n ≤ w →
    ∀ J ⊆ ports W b n false Finset.univ, ∀ I ⊆ ports W b n true Finset.univ,
      J.card = I.card → J.card ≤ n →
      ∃ L : ArcLinkage (onArcs D (bandArcs W b n)) J.card, L.starts = J ∧ L.ends = I

section Gains

variable [AddCommGroup G]

def segmentGain (W : InteriorWall D w) (φ : V → G) (s : Segment w) : G :=
  ((W.path s).arcs.map (switched D φ).gain).sum

/-- Normalize the first nail of each core spoke to potential zero and
zero each individual arc along that spoke, including split paths. Thus
the potential at each subsequent vertex is its directed prefix gain. -/
def SpokePrefixes [Fintype V] (W : InteriorWall D w) (c h : ℕ) (φ : V → G) : Prop :=
  (∀ x ∈ ports W c h false Finset.univ, φ x = 0) ∧
  ∀ (s : Segment w), s.inBand c h → s.ends.1.1.2 = s.ends.2.1.2 →
    ∀ e ∈ (W.path s).arcs, (switched D φ).gain e = 0

def PrefixLaw [Fintype V] (W : InteriorWall D w) : Prop :=
  ∀ c h : ℕ, 0 < h → c + h ≤ w → ∃ φ : V → G, SpokePrefixes W c h φ

def cycleGroup (R : GainMultidigraph V E G) : AddSubgroup G :=
  AddSubgroup.closure {g | ∃ C : SimpleCycle R, C.gain = g}

/-- Totals of linkages alone, for these fixed terminal sets. -/
def linkageTotals (R : GainMultidigraph V E G) (J I : Finset V) : Set G :=
  {g | ∃ L : ArcLinkage R J.card, L.starts = J ∧ L.ends = I ∧
    (∑ i, (L.path i).toWalk.gain) = g}

def totalDifferences (Λ : Set G) : Set G := {g | ∃ x ∈ Λ, ∃ y ∈ Λ, g = x - y}

/-- All chosen spokes point in the specified travel direction. The cyclic
distance clockwise between consecutive chosen columns is at least four. -/
def Spaced (dir : Bool) (C : Finset (Col w)) : Prop :=
  (∀ j ∈ C, downward j = dir) ∧
  ∀ a ∈ C, ∀ j ∈ C, a ≠ j → ∀ k : ℕ, 0 < k → k < 4 → (a.val + k) % (2 * w) ≠ j.val

/-- In the barber-pole comparison the first ring carries gaps `a,a+1`
for every chosen `a`. The next ring carries all the remaining gaps.
These rings are taken in the direction of travel, also for one strand. -/
def turnGain (W : InteriorWall D w) (φ : V → G) (C : Finset (Col w))
    (r s : Fin w) : G :=
  ∑ j : Col w, segmentGain W φ (.ring (if j ∈ C ∨ j ∈ C.image nextCol then r else s) j)

def pieceCount (m : ℕ) := 703 * m ^ 2

def blockHeight (l h : ℕ) := l + h + l

/-- A block has an `h`-ring core and an `l`-ring buffer at each end.
The block's terminal sets use the same positive number of spaced forward
spokes. `Λ` uses original gains. Switching in the core preserves comparisons
of linkages with equal terminal sets. The face detour and the cyclic turn
each give actual differences of two block linkage totals. -/
def BlockLaw [Fintype V] [Fintype E] [Fintype G] (W : InteriorWall D w)
    (K : AddSubgroup G) (h : ℕ) : Prop :=
  let l := Fintype.card (G ⧸ K) - 1
  let n := blockHeight l h
  ∀ b : ℕ, b + n ≤ w →
    let c := b + l
    cycleGroup (onArcs D (bandArcs W c h)) = K →
    ∀ (dir : Bool) (C : Finset (Col w)), C.Nonempty → C.card ≤ l → Spaced dir C →
      let J := ports W b n false C
      let I := ports W b n true C
      let Λ := linkageTotals (onArcs D (bandArcs W b n)) J I
      let Δ := totalDifferences Λ
      let U := AddSubgroup.closure Δ
      ∃ φ : V → G, SpokePrefixes W c h φ ∧
        (∀ (r : RowGap w), inRows c h r.val.val → inRows c h (nextRow r).val →
          ∀ j : Col w, segmentGain W φ (.ring r.val j) - segmentGain W φ (.ring (nextRow r) j)
            ∈ Δ) ∧
        (∀ r s : Fin w, r.val = (if dir then c else c + h - 1) →
          s.val = (if dir then c + 1 else c + h - 2) → turnGain W φ C r s ∈ Δ) ∧
        (∀ r : Fin w, inRows c h r.val → (∑ j : Col w, segmentGain W φ (.ring r j)) ∈ U) ∧
        U = K

/-- The trivial subgroup needs one routing zone. Otherwise there are two
outer zones and `|K|-1` blocks, each with its own two buffers. Adjacent
zones have separate port nails joined by the intervening spoke gap. -/
def returnHeight [Fintype G] (K : AddSubgroup G) (h : ℕ) : ℕ :=
  let l := Fintype.card (G ⧸ K) - 1
  if K = ⊥ then l else l + (Fintype.card K - 1) * blockHeight l h + l

def GeneratesBands [Fintype E] (W : InteriorWall D w) (K : AddSubgroup G) (h : ℕ) : Prop :=
  ∀ c : ℕ, c + h ≤ w → cycleGroup (onArcs D (bandArcs W c h)) = K

def BandReturns [Fintype V] [Fintype E] [Fintype G] (W : InteriorWall D w)
    (K : AddSubgroup G) (h : ℕ) : Prop :=
  let n := returnHeight K h
  ∀ b : ℕ, b + n ≤ w → RealizesReturns (onArcs D (bandArcs W b n))
    (ports W b n true Finset.univ) (ports W b n false Finset.univ)
    (Fintype.card (G ⧸ K) - 1) K

/-- A lift vertex records the accumulated coset. A lifted arc is indexed
by its original arc and its starting layer. -/
def quotientLift (D : GainMultidigraph V E G) (M : AddSubgroup G) :
    GainMultidigraph (V × (G ⧸ M)) (E × (G ⧸ M)) G where
  tail a := (D.tail a.1, a.2)
  head a := (D.head a.1, a.2 + QuotientAddGroup.mk' M (D.gain a.1))
  gain a := D.gain a.1

def isNail (W : InteriorWall D w) (v : V) : Prop := v ∈ Set.range W.nail

/-- Downstairs hypothesis for Menger in the lift. Each deletion of fewer
than `N` vertices leaves a nail-to-nail walk of gain outside `M`. -/
def SurvivingNailWalks (W : InteriorWall D w) (M : AddSubgroup G) (N : ℕ) : Prop :=
  ∀ X : Finset V, X.card < N → ∃ P : Walk D,
    isNail W P.start ∧ isNail W P.finish ∧ P.Avoids X ∧ P.gain ∉ M

/-- The accessible cycle and the nail lie in the same surviving strong
component. The two access directions are independent and may intersect. -/
def NailCycleAccess (W : InteriorWall D w) (M : AddSubgroup G) (N : ℕ) : Prop :=
  ∀ X : Finset V, X.card < N → ∃ n : Nail w, ∃ C : SimpleCycle D,
    C.toWalk.Avoids X ∧ C.gain ∉ M ∧ ∃ P Q : Walk D,
      P.start = W.nail n ∧ P.finish = C.start ∧ P.Avoids X ∧
      Q.start = C.start ∧ Q.finish = W.nail n ∧ Q.Avoids X

/-- Congestion counts members visiting a vertex, including endpoints. -/
def Congestion {N : ℕ} (P : Fin N → Walk D) (c : ℕ) : Prop :=
  ∀ x : V, (Finset.univ.filter fun i ↦ x ∈ (P i).verts).card ≤ c

/-- Each projected walk retains the actual arc sequence of its own lifted
path. A lifted linkage uses pairwise disjoint vertices, including both
ends. Vertices may repeat after projection. -/
def LiftedFamily [Fintype G] (W : InteriorWall D w) (M : AddSubgroup G) {N : ℕ}
    (P : Fin N → Walk D) : Prop :=
  (∃ L : ArcLinkage (quotientLift D M) N, ∀ i,
    let T := L.path i
    T.start = ((P i).start, 0) ∧ T.finish.1 = (P i).finish ∧ T.finish.2 ≠ 0 ∧
    T.arcs.map Prod.fst = (P i).arcs) ∧
  (∀ i, isNail W (P i).start ∧ isNail W (P i).finish ∧ (P i).gain ∉ M) ∧
  Congestion P (Fintype.card (G ⧸ M)) ∧ Congestion P (Fintype.card G)

/-- One family for each proper overgroup, including `K` itself. -/
abbrev Overgroup (K : AddSubgroup G) := {M : AddSubgroup G // K ≤ M ∧ M ≠ ⊤}

/-- The same index `(M, i)` refers to a selected walk piece and its two
endpoint atoms throughout the construction. Parent indices are distinct
within each overgroup's family. -/
structure Selection (D : GainMultidigraph V E G) (w : ℕ) (K : AddSubgroup G) (p N : ℕ) where
  parent : Overgroup K → (Fin p ↪ Fin N)
  piece : Overgroup K × Fin p → Walk D
  firstAtom : Overgroup K × Fin p → Atom w
  lastAtom : Overgroup K × Fin p → Atom w

variable {K : AddSubgroup G} {p N : ℕ}

def endpointAtoms (S : Selection D w K p N) (i : Overgroup K × Fin p) : Finset (Atom w) :=
  {S.firstAtom i, S.lastAtom i}

def marks (S : Selection D w K p N) : Finset (Atom w) :=
  Finset.univ.filter fun a ↦ ∃ i, a ∈ endpointAtoms S i

/-- Each piece is a contiguous segment of its parent. Its endpoints can
lie in the same atom. Distinct selections have disjoint endpoint atom
sets, including selections for different subgroups. Every wall visit of
every piece is covered by the final marks. -/
def MarkedPieces [Fintype G] (W : InteriorWall D w) (P : Overgroup K → Fin N → Walk D)
    (S : Selection D w K p N) : Prop :=
  (∀ i : Overgroup K × Fin p,
    let T := S.piece i
    let Q := P i.1 (S.parent i.1 i.2)
    T.arcs.IsInfix Q.arcs ∧ T.gain ∉ i.1.val ∧
    inAtom W T.start (S.firstAtom i) ∧ inAtom W T.finish (S.lastAtom i) ∧
    ∀ x ∈ T.verts, ∀ a, inAtom W x a → a ∈ marks S) ∧
  Pairwise (fun i j ↦ Disjoint (endpointAtoms S i) (endpointAtoms S j)) ∧
  (marks S).card ≤ 2 ^ (Fintype.card G + 1) * p

/-- A full-width band strictly inside the crop. All its ring indices are
more than two rows away from every marked atom's cell. -/
def CleanBand (S : Selection D w K p N) (b n : ℕ) : Prop :=
  0 < b ∧ 0 < n ∧ b + n < w ∧
  ∀ a ∈ marks S, a.1.1.val + 2 < b ∨ (b + n - 1) + 2 < a.1.1.val

def outsideWall [Fintype E] (W : InteriorWall D w) (b n : ℕ) : Finset E :=
  wallArcs W \ bandArcs W b n

/-- Exactly the wall arcs outside the band and the arcs of the selected pieces. -/
def exteriorArcs [Fintype E] (W : InteriorWall D w) (S : Selection D w K p N)
    (b n : ℕ) : Finset E :=
  outsideWall W b n ∪ Finset.univ.filter fun e ↦ ∃ i, e ∈ (S.piece i).arcs

/-- Deleted cells mark row indices within two and cyclic column indices
within three. A bad atom has both indices marked, possibly by deletions
in different cells. Deleted off-wall vertices mark no cell. -/
def badAtoms (W : InteriorWall D w) (X : Finset V) : Finset (Atom w) :=
  let hit (a : Atom w) := ∃ x ∈ X, inAtom W x a
  let rowMarked (r : Fin w) := ∃ a, hit a ∧ a.1.1.val ≤ r.val + 2 ∧ r.val ≤ a.1.1.val + 2
  let colMarked (j : Col w) := ∃ a, hit a ∧ ∃ k ≤ 3,
    (a.1.2.val + k) % (2 * w) = j.val ∨ (j.val + k) % (2 * w) = a.1.2.val
  Finset.univ.filter fun a ↦ rowMarked a.1.1 ∧ colMarked a.1.2

/-- A surviving piece can be reached from `A` and extended to `B` along
the remaining exterior wall. All three walks avoid `X`. The resulting
walk uses their concatenated arc lists and still has gain outside `M`. -/
def SurvivingPiece [Fintype E] (W : InteriorWall D w) (S : Selection D w K p N)
    (b n : ℕ) (A B X : Finset V) (M : Overgroup K) : Prop :=
  let outside := onArcs D (outsideWall W b n)
  let exterior := onArcs D (exteriorArcs W S b n)
  ∃ i : Fin p,
    let T := S.piece (M, i)
    Disjoint (endpointAtoms S (M, i)) (badAtoms W X) ∧ T.Avoids X ∧
    ∃ (P Q : Walk outside) (Z : Walk exterior),
      P.start ∈ A ∧ P.finish = T.start ∧ P.Avoids X ∧
      Q.start = T.finish ∧ Q.finish ∈ B ∧ Q.Avoids X ∧
      Z.start = P.start ∧ Z.finish = Q.finish ∧ Z.Avoids X ∧ Z.gain ∉ M.val ∧
      Z.arcs.map Subtype.val = P.arcs.map Subtype.val ++ T.arcs ++ Q.arcs.map Subtype.val

end Gains

end GroupOptimization.WallAccess

end
