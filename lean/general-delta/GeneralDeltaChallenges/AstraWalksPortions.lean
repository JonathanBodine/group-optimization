import GeneralDeltaChallenges.AstraWalksCells

/-! # The good-ball and maximal-profile lemmas (N.5 and N.6) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

variable {k : ℕ}

namespace Portions

def a (C : ℕ) : ℚ := 1/(500*(fragments C : ℚ))
def eta (C n : ℕ) := a C / (2*n)
def Grid (C n : ℕ) (t : ℚ) := ∃ z : ℤ, t = eta C n * z
def rounded (C n : ℕ) (t : ℚ) := min 1 (eta C n * ⌈t / eta C n⌉)
def floorAt (C n : ℕ) (t : ℚ) := eta C n * ⌊t / eta C n⌋

/-- A rounded directed metric and k portions. The remaining-length
certificate psi can be any upper bound with the required arc inequalities.
The metric d is truncated at one (including unreachable pairs). -/
structure Family (n k C : ℕ) where
  pos : 1 ≤ C
  size : 1 ≤ n
  count : k < 4*fragments C
  T : Mask n
  d : Fin n → Fin n → ℚ
  self : ∀ x, d x x = 0
  nn : ∀ x y, 0 ≤ d x y
  tri : ∀ x y z, d x z ≤ d x y + d y z
  x : Fin k → ℕ → Fin n
  last : Fin k → ℕ
  mem : ∀ i t, t ≤ last i → x i t ∈ T
  psi : Fin k → ℕ → ℚ
  nonneg : ∀ i t, t ≤ last i → 0 ≤ psi i t
  short : ∀ i, psi i 0 < a C
  cost : ∀ i t, t < last i →
    rounded C n (d (x i t) (x i (t+1))) ≤ psi i t - psi i (t+1)

structure Config (n k : ℕ) where
  cur : Fin k → ℕ
  budget : Fin k → ℚ
  ban : Fin k → Mask n

variable (P : Family n k C) (A : Config n k)

def rho (x y) := rounded C n (P.d x y)
def back (x : Fin n) (r : ℚ) := univ.filter fun y ↦ P.d y x ≤ r
def front (x : Fin n) (r : ℚ) := univ.filter fun y ↦ P.d x y ≤ r

def IsBall (Y : Mask n) := ∃ c r, Grid C n r ∧ 0 ≤ r ∧ r < 1 ∧
  (Y = back P c r ∨ Y = front P c r)

def ValidBan (X : Mask n) := X = ∅ ∨ ∃ B : Finset (Mask n), B.card ≤ k ∧
  (∀ Y ∈ B, ∃ c r, Grid C n r ∧ 1/8 ≤ r ∧ r ≤ 3/16 ∧ Y = back P c r) ∧
  ∀ v, v ∈ X ↔ ∀ Y ∈ B, v ∈ Y

def active (i : Fin k) := A.cur i ≤ P.last i
def head (i : Fin k) := P.x i (min (A.cur i) (P.last i))
def position (i : Fin k) (t : ℕ) := A.cur i ≤ t ∧ t ≤ P.last i

def remaining := P.T.filter fun x ↦
  (∃ i, active P A i ∧ x ∈ front P (head P A i) (A.budget i)) ∧
  ∀ i, x ∈ A.ban i → x ∉ back P (head P A i) (a C)

def OnPortion (v : Fin n) := ∃ i t, t ≤ P.last i ∧ P.x i t = v

structure Invariant : Prop where
  index : ∀ i, A.cur i ≤ P.last i + 1
  budgets : ∀ i, 0 ≤ A.budget i ∧ A.budget i ≤ a C ∧ Grid C n (A.budget i)
  enough : ∀ i, active P A i → P.psi i (A.cur i) ≤ A.budget i
  bans : ∀ i, ValidBan P (A.ban i)
  suffix : ∀ i t, t ≤ P.last i → (P.x i t ∈ remaining P A ↔ A.cur i ≤ t)

def NoEntry (Y : Mask n) := ∀ i t, A.cur i ≤ t → t < P.last i →
  P.x i (t+1) ∈ Y → P.x i t ∈ Y

def ball (i : Fin k) (s : ℚ) := univ.filter fun v ↦ rho P v (head P A i) ≤ s

structure Good (i : Fin k) (s : ℚ) : Prop where
  lo : 1/8 ≤ s
  hi : s ≤ 3/16
  no : NoEntry P A (ball P A i s)
  slack : ∀ l, active P A l → head P A l ∈ ball P A i s →
    rho P (head P A l) (head P A i) ≤ s - 3*a C
  exact : ball P A i s = back P (head P A i) (floorAt C n s)
  grid : Grid C n (floorAt C n s)
  bounds : 1/8 ≤ floorAt C n s ∧ floorAt C n s ≤ 3/16

def GoodBalls : Prop :=
  ∀ {n k C : ℕ} (P : Family n k C) (A : Config n k),
    ∃ s : Fin k → ℚ, ∀ i, Good P A i (s i)

variable (s : Fin k → ℚ)

def profile (l : Fin k) := univ.filter fun i ↦ active P A i ∧ head P A l ∈ ball P A i (s i)

def region (j : Fin k) := univ.filter fun v ↦ ∀ i ∈ profile P A s j, v ∈ ball P A i (s i)

def picked (j : Fin k) := univ.filter fun l ↦ active P A l ∧ head P A l ∈ region P A s j

structure Choice (j : Fin k) : Prop where
  good : ∀ i, active P A i → Good P A i (s i)
  current : active P A j
  maximal : ∀ l, active P A l → profile P A s j ⊆ profile P A s l →
    profile P A s l ⊆ profile P A s j

def SelectedHeads : Prop :=
  ∀ {n k C : ℕ} (P : Family n k C) (A : Config n k) (s : Fin k → ℚ) (j : Fin k),
    Invariant P A → Choice P A s j →
    let B := region P A s j
    let I := picked P A s j
    let u := head P A j
    (j ∈ profile P A s j ∩ I ∧ B ⊆ ball P A j (s j)) ∧
    (∀ l ∈ I, rho P u (head P A l) ≤ 3/16 ∧ rho P (head P A l) u ≤ 3/16) ∧
    NoEntry P A B ∧
    (∀ y ∉ B, ∀ l ∈ I, 3*a C < rho P y (head P A l)) ∧
    (∀ l, active P A l →
      (l ∈ I ↔ head P A l ∈ B) ∧
      ∀ q, position P A l q → P.x l q ∈ B → l ∈ I ∧
        ∀ t, A.cur l ≤ t → t ≤ q → P.x l t ∈ B) ∧
    (∀ v, OnPortion P v ∧ v ∈ remaining P A ∧ v ∈ B ↔
      ∃ l ∈ I, ∃ t, position P A l t ∧ P.x l t ∈ B ∧ P.x l t = v)

end Portions
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
