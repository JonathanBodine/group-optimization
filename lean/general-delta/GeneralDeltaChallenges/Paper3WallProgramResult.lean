import GeneralDeltaChallenges.Paper3WallProgramGraph

/-! # Theorem 3.16(3), end-to-end arithmetic machine

A chart lists the physical steps of all paths of an actual subdivision
in arbitrary common order. Each record gives the two directed vertex
indices on that step, its zero-based offset and last offset, and the two
coordinates of each end of the underlying unsubdivided link. The parallel
label vector identifies the corresponding columns of the integral row
presentation. Arbitrary input orientations and dependent rows are allowed.
No choice of a minor, subdivision within the chart, or balanced cut is
included on input.

The machine returns the ordered oriented subgraph in the sense of
`solved`, together with a mask retaining exactly its labels and every
coordinate outside the original chart. The order parameter supplied in
the host is the requested output order. The same program and polynomial
apply to all orders and both input shapes for each fixed cap and distance.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


open Grid Interior Subdivision

namespace Input

variable {G : Host} {n r h : ℕ}

structure Row (v : ℕ) where
  tail : Fin v
  head : Fin v
  pos : ℕ
  last : ℕ
  start : ℕ × ℕ
  stop : ℕ × ℕ

def Row.data {v : ℕ} (j : Row v) := Value.pair
  (.pair (.pair (.idx j.tail.val) (.idx j.head.val)) (.pair (.idx j.pos) (.idx j.last)))
  (.pair (.pair (.idx j.start.1) (.idx j.start.2)) (.pair (.idx j.stop.1) (.idx j.stop.2)))

structure ListData (G : Host) (n : ℕ) where
  wall : Bool
  f : Fin n → Fin G.N
  rows : Fin n → Row G.v

def records {I V : Type} {a b : I → V} (G : Host) (wall : Bool)
    (addr : V → ℕ × ℕ) (M : Mapping G.a G.b Set.univ a b)
    (e : Fin n ≃ Subdivision.Steps M.d) : ListData G n where
  wall := wall
  f := M.steps ∘ e
  rows i := ⟨M.nodes (source a M.d (e i)),M.nodes (target b M.d (e i)),
    (e i).2.val,M.d (e i).1,addr (a (e i).1),addr (b (e i).1)⟩

def coords (p : Grid.Vertex r) := (p.1.val,p.2.val)

inductive Chart (G : Host) (r n : ℕ) : Type
  | wall (M : Mapping G.a G.b Set.univ (lo r) (hi r)) (e : Fin n ≃ Subdivision.Steps M.d)
  | grid (M : Mapping G.a G.b Set.univ (left : Edge r → Vertex r) right)
      (e : Fin n ≃ Subdivision.Steps M.d)

def Chart.list : Chart G r n → ListData G n
  | .wall M e => records G true (coords ∘ Subtype.val) M e
  | .grid M e => records G false coords M e

def ListData.data (L : ListData G n) := Value.pair (.bit L.wall)
  (.pair (indices L.f) (.vec n fun j ↦ (L.rows j).data))

def src (P : Chart G r n) (H : Matrix (Fin h) (Fin G.N) ℤ) :=
  Value.pair (.pair (.idx 1) (.rat 1))
    (.pair G.data (.pair P.list.data (.integerMatrix H)))

def Chart.space (P : Chart G r n) := WallGraph.graph (G.a ∘ P.list.f) (G.b ∘ P.list.f)

def retained {l : ℕ} (f : Fin n → Fin G.N) (g : Fin l → Fin G.N) :=
  Finset.univ.filter fun j ↦ j ∉ Set.range f ∨ j ∈ Set.range g

def answer (P : Chart G r n) (H : Matrix (Fin h) (Fin G.N) ℤ) (out : Value) :=
  ∃ (l : ℕ) (g : Fin l → Fin G.N) (v s : Value),
    out = .pair (.pair (.pair (indices g) v) s) (.mask (retained (G := G) P.list.f g)) ∧
    solved G (Cap.rowSpace H) (.pair (.pair (indices g) v) s) (Set.range P.list.f)

def ExtractionMachine : Prop :=
  ∀ D B : ℕ, ∃ (C : ℕ) (q : ICode) (d e : ℕ), 0 < C ∧
    ∀ {G : Host} {r n h : ℕ} (P : Chart G r n) (H : Matrix (Fin h) (Fin G.N) ℤ),
    C * G.t ≤ r → Cap.rho (Cap.rowSpace H) ≤ D →
    Binary.distance (copies (Saturation.modTwo (Cap.rowSpace H)) P.list.f) P.space ≤ B →
    Runs q d e (G.N+G.v+h+n+r) (src P H) (answer P H)

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
