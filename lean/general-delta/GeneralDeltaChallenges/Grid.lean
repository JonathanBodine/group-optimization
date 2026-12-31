import GeneralDeltaChallenges.Regularity

/-! # Unit squares and binary cuts in the square grid -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary

abbrev Vertex (n : ℕ) := Fin (n + 1) × Fin (n + 1)

abbrev Edge (n : ℕ) := (Fin n × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin n)

variable {n : ℕ}

/-- The four edges of the unit square at (i,j). -/
def sides (i j : Fin n) : Set (Edge n) :=
  {Sum.inl (i,j.castSucc), Sum.inl (i,j.succ), Sum.inr (i.castSucc,j), Sum.inr (i.succ,j)}

def Mixed (S : Set (Edge n)) (i j : Fin n) : Prop :=
  (∃ e ∈ sides i j, e ∈ S) ∧ (∃ e ∈ sides i j, e ∉ S)

def rows (S : Set (Edge n)) : Set (Fin n) := {i | ∃ j, Mixed S i j}

def cols (S : Set (Edge n)) : Set (Fin n) := {j | ∃ i, Mixed S i j}

def difference (n : ℕ) : (Vertex n → ZMod 2) →ₗ[ZMod 2] (Edge n → ZMod 2) where
  toFun x := Sum.elim
    (fun e ↦ x (e.1.castSucc,e.2) - x (e.1.succ,e.2))
    (fun e ↦ x (e.1,e.2.castSucc) - x (e.1,e.2.succ))
  map_add' _ _ := by funext e; cases e <;> simp <;> abel
  map_smul' _ _ := by funext e; cases e <;> simp [mul_sub]

def gradient (n : ℕ) := LinearMap.range (difference n)

/-- If each axis has few mixed lines, a half-sized color class cannot exist. -/
def Bisection : Prop :=
  ∀ (n k : ℕ) (S : Set (Edge n)), Nat.card S = n * (n+1) →
    Nat.card (rows S) ≤ k → Nat.card (cols S) ≤ k → n ≤ 2 * k

/-- A cut of order w meets at most 2w mixed lines in each direction. -/
def MixedLines : Prop :=
  ∀ (n : ℕ) (S : Set (Edge n)),
    Nat.card (rows S) ≤ 2 * cutOrder (gradient n) S ∧
    Nat.card (cols S) ≤ 2 * cutOrder (gradient n) S

end GroupOptimization.GeneralDeltaIP.Grid
