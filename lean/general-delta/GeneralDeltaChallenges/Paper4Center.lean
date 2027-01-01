import GeneralDeltaChallenges.Paper4Pruning
import GeneralDeltaChallenges.PortEncode
import GeneralDeltaChallenges.PathGraphic
import GeneralDeltaChallenges.MarkEnds

/-! # Lemma 4.6, explicit center and wing views of one tree

The program returns every center. Its output records native labels, the
polarity, a TU wing for each incident edge, and either binary rows or
endpoint arrays. A two-row chart stores each wing matrix with the same
fixed two optional reading rows as in the signing statements. Its actual
port columns are the first zero, one or three columns of the marker.
A center reserves three slots per tree edge. Unused slots and nonnative
positions are identically zero, so preserving labels simply pads the
center by loops.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4

open GroupSFM.Machine Binary PortChart DisplayTree
open Pruning (Tree)
open scoped Classical

namespace Center

def count (d : ℕ) := if d = 0 then 0 else if d = 1 then 1 else 3

def allowed (d : ℕ) (t : Triple) :=
  (d = 0 → t 0 = 0) ∧ (d ≤ 1 → t 1 = 0) ∧ t 2 = if d = 2 then t 0 + t 1 else 0

structure Wing (e : ℕ) where
  d : ℕ
  r : ℕ
  chart : Table (Fin e) r ℤ

variable {e n m k b : ℕ}

abbrev Port (d : ℕ) := {i : Fin 3 // i.val < count d}

def Wing.block (D : Wing e) :=
  D.chart.extended.submatrix id (Sum.map id (@Subtype.val (Fin 3) (fun i ↦ i.val < count D.d)))

def Wing.encode (D : Wing e) := Value.pair (.idx D.d) (integral D.chart)

/-- Equality at an actual port is the gluing equation. Padded coordinates
are constrained to zero only outside the port set. -/
def Wing.reads (D : Wing e) (z : Fin e → Bin) (t : Triple) :=
  (∀ i : Fin 3, count D.d ≤ i.val → t i = 0) ∧
    Sum.elim z (fun i : Port D.d ↦ t i) ∈ Binary.rowSpace D.block

structure Valid (W : DisplayTree.Space n) (X : Finset (Fin n)) (D : Wing X.card) : Prop where
  rank : D.d = cutOrder W (↑X)
  few : D.d ≤ 2
  arity : Fintype.card (Port D.d) ∈ ({0,1,3} : Finset ℕ)
  tu : D.block.IsTotallyUnimodular
  projection : ∀ z, z ∈ DisplayTree.segment W X false ↔ ∃ t, D.reads z t
  section_eq : ∀ z, z ∈ DisplayTree.segment W X true ↔ D.reads z 0
  unique : ∀ z t t', D.reads z t → D.reads z t' → t = t'
  exact : ∀ t, (∃ z, D.reads z t) ↔ allowed D.d t

def mode (W : DisplayTree.Space n) (p : Bool) := if p then dual W else W

abbrev Sites (n k : ℕ) := Fin (n + (k + (k + k)))

def label (k : ℕ) (i : Fin n) : Sites n k := Fin.castAdd _ i

def slot (n : ℕ) (j : Fin k) : Fin 3 → Sites n k :=
  ![Fin.natAdd n (Fin.castAdd (k+k) j),
    Fin.natAdd n (Fin.natAdd k (Fin.castAdd k j)),
    Fin.natAdd n (Fin.natAdd k (Fin.natAdd k j))]

def native (A : Tree n m k) (u : Fin m) := Finset.univ.filter fun i ↦ A.home i = u

abbrev Bundle (A : Tree n m k) (u : Fin m) := ∀ j, Wing (A.away u j).card

variable (A : Tree n m k) (u : Fin m) (D : Bundle A u)

def agrees (x : Fin n → Bin) (y : Sites n k → Bin) :=
  (∀ i, y (label k i) = if i ∈ native A u then x i else 0) ∧
  ∀ j, if A.meets u j then
      (D j).reads (x ∘ (A.away u j).orderEmbOfFin rfl) (y ∘ slot n j)
    else y ∘ slot n j = 0

/-- Matching the wings with the center recovers exactly the required
space. Conversely every center word extends to a word of that space. -/
structure View (W : DisplayTree.Space n) (V : PortChart.Space (Sites n k)) : Prop where
  wings : ∀ j, A.meets u j → Valid W (A.away u j) (D j)
  represents : ∀ x, x ∈ W ↔ ∃ y ∈ V, agrees A u D x y
  extends_all : ∀ y, y ∈ V ↔ ∃ x ∈ W, agrees A u D x y

def network (G : Mark.Ends (Sites n k) (Fin b)) :=
  ∀ j, A.meets u j →
    ((D j).d = 1 → G.tail (slot n j 0) ≠ G.head (slot n j 0)) ∧
    ((D j).d = 2 → ∃ a, Mark.IsCycle G (slot n j) a)

def encoded (p : Bool) (out : Value) := Value.pair (.mask (native A u)) (.pair (.bit p)
  (.pair (.vec k fun j ↦ .pair (.mask (A.away u j)) (D j).encode) out))

def answer (A : Tree n m k) (u : Fin m) (W : DisplayTree.Space n) (y : Value) :=
  ∃ (D : Bundle A u) (p : Bool) (V : PortChart.Space (Sites n k)),
    View A u D (mode W p) V ∧
    ((p = false ∧ Module.finrank Bin V ≤ 5 ∧
      ∃ (r : ℕ) (M : Matrix (Fin r) (Sites n k) Bin),
        V = BinaryCode.space M ∧ y = encoded A u D p (.pair (.bit false) (BinaryCode.matrix M))) ∨
    ∃ (b : ℕ) (G : Mark.Ends (Sites n k) (Fin b)),
      V = Mark.tension G ∧ network A u D G ∧
      y = encoded A u D p (.pair (.bit true) (PathTest.graph G.tail G.head)))

structure Input where
  n : ℕ
  r : ℕ
  T : Matrix (Fin r) (Fin n) ℤ
  pos : 1 ≤ n
  tu : T.IsTotallyUnimodular

def Input.source (i : Input) := RecoverRegular.capSource i.T

def Input.accept (C : ℕ) (i : Input) (y : Value) :=
  ∃ (m k : ℕ) (A : Tree i.n m k) (out : Fin m → Value),
    m ≤ C * i.n ∧ (∀ j, cutOrder (Binary.rowSpace i.T) (↑(A.side j)) ≤ 2) ∧
    (∀ u, answer A u (Binary.rowSpace i.T) (out u)) ∧ y = .pair A.encode (.vec m out)

end Center

def CenterWingView : Prop := ∃ C, BitRun Center.Input.source (Center.Input.accept C)

end GroupOptimization.GeneralDeltaIP.Paper.S4
