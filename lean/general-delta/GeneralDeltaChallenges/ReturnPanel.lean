import GeneralDeltaChallenges.Obstruction

/-! # Protected rectangles and their ordered boundary ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}

structure Panel (h w m n : ℕ) where
  top : ℕ
  left : ℕ
  vertical : top + m ≤ h
  horizontal : left + n ≤ w
  even : top % 2 = 0
  tall : 2 ≤ m

namespace Panel

def atRow (P : Panel h w m n) (i : Fin m) : Fin h :=
  ⟨P.top + i.val, by have := P.vertical; omega⟩

def atCol (P : Panel h w m n) (j : Fin n) : Fin w :=
  ⟨P.left + j.val, by have := P.horizontal; omega⟩

def index (P : Panel h w m n) (i : Fin m × Fin n) : Fin h × Fin w :=
  (P.atRow i.1,P.atCol i.2)

def upper (P : Panel h w m n) : Fin m := ⟨0,by have := P.tall; omega⟩

def lower (P : Panel h w m n) : Fin m := ⟨m-1,by have := P.tall; omega⟩

def ports (P : Panel h w m n) (M : Mesh f h w) : Terminals V n
  | (false,j) => mate (M.root (P.index (P.upper,j)))
  | (true,j) => M.root (P.index (P.lower,j))

/-- On the top row only the roots are kept. This leaves the whole
incoming portion of each top cell available to the exterior. -/
def region (P : Panel h w m n) (M : Mesh f h w) (A : Set (Fin m × Fin n)) : Set V :=
  {v | ∃ i ∈ A, v ∈ M.cell (P.index i) ∧
    (i.1.val = 0 → v = (M.root (P.index i)).1)}

def zone (P : Panel h w m n) (M : Mesh f h w) := P.region M Set.univ

/-- Only sites on connections between roots require protection.
A contact with this set has access to a root in each direction. -/
def room (P : Panel h w m n) (M : Mesh f h w) : Set V :=
  {v | ∃ i j, ∃ x : State V, x.1 = v ∧
    Connect f (P.zone M) (M.root (P.index i)) x ∧
    Connect f (P.zone M) x (M.root (P.index j))}

def strip (P : Panel h w m n) (M : Mesh f h w) : Set V :=
  {v | ∃ (i : Fin h) (j : Fin n), v ∈ M.cell (i,P.atCol j)}

end Panel

def PanelInterior : Prop :=
  ∀ {I V : Type} (f : I → Dart V) {h w m n : ℕ} (M : Mesh f h w) (P : Panel h w m n)
    (k : ℕ), 4*(8*k)+2 ≤ m → m % 2 = 0 →
    Separated (P.ports M) ∧ Interior f (P.room M) (P.ports M) k

end GroupOptimization.GeneralDeltaIP.Flow
