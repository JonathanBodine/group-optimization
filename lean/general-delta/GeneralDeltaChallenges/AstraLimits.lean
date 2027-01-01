import GeneralDeltaChallenges.AstraReadings
import GeneralDeltaChallenges.AstraPotentials

/-! # Theorems 15.4 and 16.1. Bounded input without a supplied coordinate cap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box
open Stable.Clause (Literal)

variable {n : ℕ}

/-- One entry per signed reading. Absence is represented by none.
For repeated readings one retains the smallest upper bound. -/
structure Limits (n : ℕ) where
  single : Literal (Fin n) → Option ℤ
  double : Literal (Fin n) → Literal (Fin n) → Option ℤ
  symm : ∀ i j, double i j = double j i

/-- The remaining numerical data for bounding the coordinates are
copies of the two-sided endpoints or the listed table traces. -/
structure Entries where
  m : ℕ
  v : Vec ℤ m

namespace Limits

variable (A : Limits n) (t : Entries)

def valid (x : Vec ℤ n) : Prop :=
  (∀ i b, A.single i = some b → atLit x i ≤ b) ∧
  ∀ i j, i.1 ≠ j.1 → ∀ b, A.double i j = some b → atLit x i + atLit x j ≤ b

def list (n : ℕ) := (Numbering.fin n).node

def field (a : Option ℤ) : Value := .pair (.bit a.isSome) (.rat (a.getD 0))

def input := Value.pair ((list n).table fun i ↦ field (A.single i))
  (.pair ((list n).table fun i ↦ (list n).table fun j ↦ field (A.double i j))
    (.integerVector t.v))

def height :=
  let L := list n
  1 + (∑ i, (A.single (L.e i) |>.getD 0).natAbs) +
    (∑ i, ∑ j, (A.double (L.e i) (L.e j) |>.getD 0).natAbs) +
    ∑ i, (t.v i).natAbs

def cap := (n + 1) * A.height t

def system : Stable.Box.System (Fin n) where
  k := A.cap t
  upper i := min ((A.single i).getD (A.cap t : ℤ)) (A.cap t : ℤ)
  bound i j := (A.double i j).getD (2 * (A.cap t : ℤ))
  box i := min_le_right _ _
  symm i j := by rw [A.symm i j]

def sameGraph : Prop :=
  ∀ i j, edge (A.system t) i j ↔ i.1 ≠ j.1 ∧ (A.double i j).isSome

end Limits

/-- Bounded integral projection. This also allows any instance with
a bounded real relaxation, as well as infeasible instances. -/
def confined (P : Vec ℤ n → Prop) := ∃ b : ℕ, ∀ x, P x → ∀ i, |x i| ≤ (b : ℤ)

structure ReadBlock where
  n : ℕ
  A : Limits n
  c : Vec ℤ n
  s : ℕ
  R : Fin s → Reading n
  l : Fin s → ℤ
  len : Fin s → ℕ

namespace ReadBlock

variable (J : ReadBlock)

def extra : Entries := ⟨2 * J.s,fun i ↦
  let j := finProdFinEquiv.symm i
  if j.1 = 0 then J.l j.2 else J.l j.2 + J.len j.2⟩

def part : Part := ⟨J.n,J.A.system J.extra,J.c,J.s,J.R,J.l,J.len⟩
def valid (x : Vec ℤ J.n) :=
  J.A.valid x ∧ ∀ i, J.l i ≤ diff (J.R i) x ∧ diff (J.R i) x < J.l i + J.len i

def data := Value.pair (J.A.input J.extra) (.pair (.integerVector J.c) (.pair
  (.vec J.s fun i ↦ .pair (.rat (J.l i)) (.idx (J.len i)))
  (.vec J.s fun i ↦ .vec 3 fun a ↦ site (J.part.p i a))))

end ReadBlock

structure Reads where
  r : ℕ
  J : Fin r → ReadBlock

namespace Reads

variable (P : Reads)
def pairs : Pairs := ⟨P.r,fun i ↦ (P.J i).part⟩
def input := Value.pair (.pair (.idx 1) (.rat 1)) (.vec P.r fun i ↦ (P.J i).data)
def good (q : ℕ) := ∀ i, confined (P.J i).valid ∧ (P.J i).part.packed q

def accepts (g d : ℕ) (v : Value) : Prop :=
  (∀ i, (P.J i).A.sameGraph (P.J i).extra) ∧
  (∀ i x, (P.J i).part.valid x ↔ (P.J i).valid x) ∧
  ∃ X, v = .list P.pairs.code X ∧ P.pairs.hits g d X

end Reads

/-- One program takes optional reading bounds and designated intervals.
Its input includes neither a coordinate bound nor any label data. -/
def BoundedReadings : Prop :=
  ∀ q g d : ℕ, ∃ (p : ICode) (u e : ℕ), ∀ P : Reads, P.good q →
    Runs p u e P.pairs.size P.input (P.accepts g d)

structure TableBlock where
  n : ℕ
  s : ℕ
  A : Limits n
  w : Vec ℤ n
  T : Fin s → Rows
  p : Fin s → Fin 3 → Site n

namespace TableBlock

variable (J : TableBlock)

abbrev Slot := Σ i : Fin J.s, Fin (J.T i).m × Fin 3

def extra : Entries := ⟨Fintype.card J.Slot,fun i ↦
  let j := (Fintype.equivFin J.Slot).symm i
  (J.T j.1).q j.2.1 j.2.2⟩

def block : Component := ⟨J.n,J.s,J.A.system J.extra,J.w,J.T,J.p⟩

def valid (x : Vec ℤ J.n) (y : J.block.Stamp) : Prop :=
  J.A.valid x ∧ ∀ i, (J.T i).q (y i) = cycd (terminal J.block i x)

def data := Value.pair (J.A.input J.extra) (.pair (.integerVector J.w)
  (.pair (.vec J.s fun i ↦ (J.T i).input) (.vec J.s fun i ↦ .vec 3 fun a ↦ site (J.p i a))))

end TableBlock

structure Menus where
  r : ℕ
  J : Fin r → TableBlock

namespace Menus

variable (P : Menus)
def cluster : Cluster := ⟨P.r,fun i ↦ (P.J i).block⟩
def input := Value.pair (.pair (.idx 1) (.rat 1)) (.vec P.r fun i ↦ (P.J i).data)
def good (q : ℕ) := ∀ i, (confined fun x ↦ ∃ y, (P.J i).valid x y) ∧ Good (P.J i).block q

def accepts (g d : ℕ) (v : Value) : Prop :=
  (∀ i, (P.J i).A.sameGraph (P.J i).extra) ∧
  (∀ i x, (P.J i).block.feasible x ↔ (P.J i).valid x.1 x.2) ∧
  ∃ X, v = .list P.cluster.code X ∧ Covers P.cluster g d X

end Menus

/-- The table version takes the listed traces and options. The size
bound counts the dimensions and entries, independently of their values. -/
def BoundedPotentials : Prop :=
  ∀ q g d : ℕ, ∃ (p : ICode) (u e : ℕ), ∀ P : Menus, P.good q →
    Runs p u e P.cluster.size P.input (P.accepts g d)

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
