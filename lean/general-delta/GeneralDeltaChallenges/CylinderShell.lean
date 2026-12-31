import GeneralDeltaChallenges.Cylinder

/-! # Bringing a ring inward while retaining the original perimeter -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Layer (m : ℕ) := Fin (m+2)
abbrev Tube (m : ℕ) := Site (4*m+3) (m+1)

def clip (d t : Layer m) := max d (min d.rev t)

def clamp (d : Layer m) (u : Vertex (m+1)) : Vertex (m+1) :=
  (clip d u.1,clip d u.2)

def shell (v : Vertex (m+1)) :=
  {x : Tube m | x.1 ≤ x.1.rev ∧ clamp x.1 (boundary (n := m) x.2) = v}

def cornerStep (a : Fin 4) := a + 1

def label (a : Fin 4) : Layer m → Rim m :=
  Fin.lastCases (slot (cornerStep a) 0) (slot a)

def place (d : Layer m) (a : Fin 4) (t : Layer m) : Tube m := (d,label a t)

def face (d : Layer m) (a : Fin 4) (t : Layer m) : Vertex (m+1) :=
  ![(t,d),(d.rev,t),(t.rev,d.rev),(d,t.rev)] a

def Around : Prop :=
  ∀ {m : ℕ} (d : Layer m) (a : Fin 4) (t : Fin (m+1)),
    Adj origin dest Set.univ (place d a t.castSucc) (place d a t.succ)

def Inward : Prop :=
  ∀ {m : ℕ} (d : Fin (m+1)) (a : Fin 4) (t : Layer m),
    Adj origin dest Set.univ (place d.castSucc a t) (place d.succ a t)

def Belongs : Prop :=
  ∀ {m : ℕ} {d : Layer m}, d ≤ d.rev → ∀ (a : Fin 4) (t : Layer m),
    place d a t ∈ shell (face d a (clip d t))

def meeting (u v : Vertex (m+1)) :=
  ∃ x ∈ shell u, ∃ y ∈ shell v, Adj origin dest Set.univ x y

def GridLinks : Prop :=
  ∀ {m : ℕ} (e : Edge (m+1)), meeting (left e) (right e)

def Folded : Prop :=
  ∀ {m : ℕ} (v : Vertex (m+1)), Tied origin dest Set.univ (shell v)

def ShellModel : Prop :=
  ∀ m : ℕ, Model origin dest Set.univ left right (shell (m := m)) ∧
    ∀ i : Rim m, contacts (m+1) i ∈ shell (boundary i)

end GroupOptimization.GeneralDeltaIP.Cylinder
