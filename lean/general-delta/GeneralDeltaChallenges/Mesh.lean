import GeneralDeltaChallenges.FenceObstruction

/-! # A rectangular mesh with disjoint physical cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open Relation

variable {V I : Type} {h w : ℕ}

/-- All positions after the start lie in the given physical region. -/
abbrev Transit (f : I → Dart V) (A : Set V) : State V → State V → Prop :=
  ReflTransGen (fun x y ↦ (directed f).Adj x y ∧ y.1 ∈ A)

def Connect (f : I → Dart V) (A : Set V) (x y : State V) : Prop :=
  x.1 ∈ A ∧ Transit f A x y

/-- The rectangular grid, downward in the columns and alternating
between increasing and decreasing columns along the rows.
The two extra truth values specialize the earlier board formula
to all horizontal rows and no wraparound edges. -/
def lattice (h w : ℕ) : Digraph (Fin h × Fin w) where
  Adj x y :=
    (x.2 = y.2 ∧ x.1.val + 1 = y.1.val) ∨
    (x.1 = y.1 ∧ True ∧
      ((x.1.val % 2 = 0 ∧ x.2.val + 1 = y.2.val) ∨
       (x.1.val % 2 = 1 ∧ y.2.val + 1 = x.2.val))) ∨
    (x.1.val + 1 = h ∧ y.1.val = 0 ∧ False)

/-- A step of the rectangular grid travels entirely in the physical
cell of the target after leaving the root of the source. -/
structure Mesh (f : I → Dart V) (h w : ℕ) where
  cell : Fin h × Fin w → Set V
  root : Fin h × Fin w → State V
  mem : ∀ i, (root i).1 ∈ cell i
  separate : ∀ ⦃v i j⦄, v ∈ cell i → v ∈ cell j → i = j
  step : ∀ ⦃i j⦄, (lattice h w).Adj i j → Transit f (cell j) (root i) (root j)
  /-- In the opposite reading the target root is left immediately.
  This keeps an exterior path off the top boundary of a protected region. -/
  retreat : ∀ ⦃i j⦄, (lattice h w).Adj i j →
    Transit f (insert (root i).1 (cell j \ {(root j).1})) (mate (root j)) (mate (root i))

def FixedMesh {f : I → Dart V} (M : Mesh f h w) (R : Finset V) (b c : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Center f (R \ X) T →
    (univ.filter fun j ↦ ∃ i, M.root (i,j) ∉ T).card ≤ c * X.card

def BoardMesh : Prop :=
  ∀ {I V : Type} (f : I → Dart V) (R : Finset V) (s b c : ℕ), 2 ≤ s →
    Board f R b c s → ∃ M : Mesh f (2*s) s, FixedMesh M R b c

end GroupOptimization.GeneralDeltaIP.Flow
