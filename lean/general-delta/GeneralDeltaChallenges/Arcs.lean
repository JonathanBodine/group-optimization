import GeneralDeltaChallenges.RecordsGap
import GeneralDeltaChallenges.InteriorStars

/-! # Routing along and inside the perimeter -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Arcs

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Interior SquareTest Records

variable {I J K V W C : Type} {n m h d t k p r : ℕ}

def normal (i : Rim n) (d : ℕ) : Vertex n :=
  let u : Fin (n+1) := ⟨min d n, by omega⟩
  let x := pos i
  ![(x,u), (u.rev,x), (x.rev,u.rev), (u,x.rev)] (side i)

def band (a b : Rim n) (d : ℕ) : Set (Vertex n) :=
  {v | ∃ i ∈ Set.Icc a b, safe d i ∧ normal i d = v}

def inside (a b : Rim n) (d : ℕ) : Set (Vertex n) :=
  band a b d ∪ {v | ∃ e, 0 < e ∧ e ≤ d ∧ (v = normal a e ∨ v = normal b e)}

def flat (S : Set (Vertex n)) (x : Bits (Vertex n)) :=
  ∀ e : Edge n, left e ∈ S → right e ∈ S → x (left e) = x (right e)

def adjacent (a b : Vertex n) :=
  ∃ e : Edge n, (left e = a ∧ right e = b) ∨ (left e = b ∧ right e = a)

def NextTo (S : Set (Vertex n)) (a b : Vertex n) :=
  ∃ u ∈ S, adjacent u b ∧ ∀ x, flat S x → x a = x u

def Level : Prop :=
  ∀ {n d : ℕ} {a b : Rim n}, a ≤ b → safe d a → safe d b →
    ∀ x, flat (band a b d) x → x (normal a d) = x (normal b d)

def Turn : Prop :=
  ∀ {n d : ℕ} {a b : Rim n}, a < b → safe d a → safe d b → 0 < d →
    NextTo (insert (rimCell a) (inside a b d)) (rimCell a) (rimCell b)

def Depth : Prop :=
  ∀ {n d t : ℕ} {a b : Rim n}, safe d a → safe t b → normal a d = normal b t →
    d = t ∧ (safe (d+1) a → a = b)

def Nested : Prop :=
  ∀ {n d t : ℕ} {a b u v : Rim n}, a < u → u < v → v < b →
    safe (d+1) a → safe (d+1) b → safe (t+1) u → safe (t+1) v →
    t < d → Disjoint (inside a b d) (inside u v t)

def Off : Prop :=
  ∀ {n d : ℕ} {a b : Rim n}, 0 < d → safe d a → safe d b →
    Disjoint (inside a b d) (Set.range rimCell)

end GroupOptimization.GeneralDeltaIP.Arcs
