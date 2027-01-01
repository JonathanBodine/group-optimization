import GeneralDeltaChallenges.DisplayReport

/-! # Lemma 4.7, cap descent or center pruning

The tree is arbitrary and is represented by oriented edges with the
label sets on their child sides. A removal is an edge index at the
center together with one bit. The bit chooses between section and
projection on the remaining labels. Surviving matrices are written
on the original labels, with removed coordinates identically zero.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4

open GroupSFM.Machine GroupConstrainedIP Assembly Finset
open Binary DisplayTree Saturation
open scoped Classical

namespace Pruning

def width (D b : ℕ) := 2 + b + 2 * Nat.log 2 D

def limit (D b : ℕ) := Nat.log 2 D + b + (Nat.log 2 D)^2

structure Tree (n m k : ℕ) where
  T : Rooted m k
  home : Fin n → Fin m

variable {n m k : ℕ} (A : Tree n m k)

def Tree.side (j : Fin k) := univ.filter fun i ↦ A.home i ∈ A.T.branch j

def Tree.meets (u : Fin m) (j : Fin k) := A.T.parent j = u ∨ A.T.child j = u

def Tree.away (u : Fin m) (j : Fin k) :=
  if A.T.parent j = u then A.side j else (A.side j)ᶜ

def Tree.encode := Value.pair (.idx m) (.vec k fun j ↦
  .pair (.idx (A.T.parent j).val) (.pair (.idx (A.T.child j).val) (.mask (A.side j))))

def Tree.center (L : Rational n) (u : Fin m) :=
  ∀ j, A.meets u j → Cap.rho (sectionSpace L (↑(A.away u j))) = 1

abbrev Actions (k : ℕ) := List (Fin k × Bool)

def record : Actions k → Value
  | [] => .bit false
  | (j,p)::s => .pair (.pair (.idx j.val) (.bit p)) (record s)

variable {K : Type} [Field K]

/-- The minor is extended by zeros to keep the original indexing. -/
def remove (V : Submodule K (Fin n → K)) (X : Finset (Fin n)) (pin : Bool) :=
  cutSum (↑X : Set (Fin n))ᶜ (slice V (↑X : Set (Fin n))ᶜ pin) ⊥

def Tree.follow (A : Tree n m k) (u : Fin m) (V : Submodule K (Fin n → K)) :
    Actions k → Submodule K (Fin n → K)
  | [] => V
  | (j,p)::s => Tree.follow A u (remove V (A.away u j) p) s

def Tree.lives (u : Fin m) (s : Actions k) (i : Fin n) :=
  ∀ j ∈ s.map Prod.fst, i ∉ A.away u j

/-- The direct sum is specified pointwise. On each removed wing it
admits exactly the original section, independently of the remaining
labels where it admits exactly the final minor. -/
def Tree.restored (u : Fin m) (s : Actions k) (L V R : Rational n) :=
  ∀ x, x ∈ R ↔
    (∀ j ∈ s.map Prod.fst,
      restrictCoords ℚ (↑(A.away u j)) x ∈ sectionSpace L (↑(A.away u j))) ∧
    ∃ y ∈ V, ∀ i, A.lives u s i → y i = x i

def Tree.pruned (D b : ℕ) (L : Rational n) (W : DisplayTree.Space n)
    (u : Fin m) (s : Actions k) (V : Rational n) (U : DisplayTree.Space n) :=
  A.center L u ∧ s.length ≤ limit D b ∧ (s.map Prod.fst).Nodup ∧
  (∀ j ∈ s.map Prod.fst, A.meets u j) ∧
  V = A.follow u L s ∧ U = A.follow u W s ∧
  Cap.rho V ≤ Cap.rho L ∧ codimSum (modTwo V) U ≤ b + (Nat.log 2 D)^2 ∧
  (∀ j, A.meets u j → j ∉ s.map Prod.fst → clean V U (↑(A.away u j))) ∧
  ∃ R, A.restored u s L V R ∧ distance L R ≤ 2 * limit D b * width D b

def reduced (D b : ℕ) (L : Rational n) (W : DisplayTree.Space n) (X : Finset (Fin n)) :=
  Cap.rho (project L (↑X)) ≤ D/2 ∧
  codimSum (modTwo (project L (↑X))) (project W (↑X)) ≤ b + Nat.log 2 D

def descent (D b : ℕ) (L : Rational n) (W : DisplayTree.Space n) (X : Finset (Fin n)) :=
  cutOrder L (↑X) ≤ width D b ∧ reduced D b L W X ∧ reduced D b L W Xᶜ

def Tree.answer (D b : ℕ) (L : Rational n) (W : DisplayTree.Space n) (out : Value) :=
  (∃ j, descent D b L W (A.side j) ∧ out = .pair (.bit true) (.idx j.val)) ∨
    ∃ (u : Fin m) (s : Actions k) (r a : ℕ) (H : Matrix (Fin r) (Fin n) ℤ)
      (B : Matrix (Fin a) (Fin n) (ZMod 2)),
      A.pruned D b L W u s (Cap.rowSpace H) (BinaryCode.space B) ∧
      out = .pair (.bit false) (.pair (.idx u.val) (.pair (record s)
        (.pair (RecoverRegular.capSource H) (SignTable.source B))))

structure Input (D b : ℕ) where
  n : ℕ
  m : ℕ
  k : ℕ
  r : ℕ
  a : ℕ
  A : Tree n m k
  H : Matrix (Fin r) (Fin n) ℤ
  T : Matrix (Fin a) (Fin n) ℤ
  tu : T.IsTotallyUnimodular
  cap : Cap.rho (Cap.rowSpace H) ≤ D
  near : codimSum (modTwo (Cap.rowSpace H)) (Binary.rowSpace T) ≤ b
  order : ∀ j, cutOrder (Binary.rowSpace T) (↑(A.side j)) ≤ 2

variable {D b : ℕ}

def Input.source (i : Input D b) :=
  Value.pair (RecoverRegular.capSource i.H) (.pair (.integerMatrix i.T) i.A.encode)

def Input.accept (i : Input D b) :=
  i.A.answer D b (Cap.rowSpace i.H) (Binary.rowSpace i.T)

end Pruning

/-- A deterministic polynomial-binary-time program. The rational
generators need not be independent. -/
def CapDescentOrPruning : Prop :=
  ∀ D b : ℕ, 0 < D → BitRun (@Pruning.Input.source D b) Pruning.Input.accept

end GroupOptimization.GeneralDeltaIP.Paper.S4
