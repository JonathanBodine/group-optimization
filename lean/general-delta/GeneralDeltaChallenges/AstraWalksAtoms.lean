import GeneralDeltaChallenges.AstraWalksShifts

/-! # Appendix J. Marking positions and deleting physical vertices

The walk index can distinguish repetitions of a walk. Its vertex sequence
records only the physical vertices. All other data including states and gains
can be used by the rule via the index. The congestion bound counts distinct
walks meeting a physical vertex, relaxing the two state multiplicity bounds.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns.Atoms
open Finset
open scoped Classical

variable {V A W H K : Type} {g m t M P T : ℕ}

def rules (g : ℕ) := g*(g-1)+2
def pieces (g m : ℕ) := 100000*(g+1)*(m+2)^2
def budget (g m : ℕ) := 10*g*(rules g+1)*(pieces g m+1)

structure Data (V A W : Type) where
  atom : V → Option A
  marking : A → Prop
  len : W → ℕ
  v : W → ℕ → V

def Data.atPos (D : Data V A W) (w : W) (i : ℕ) (a : A) :=
  D.atom (D.v w i) = some a ∧ D.marking a

def Data.hit (D : Data V A W) (w : W) (x : V) := ∃ i ≤ D.len w, D.v w i = x

def Data.nail (D : Data V A W) (x : V) :=
  ∃ a, D.atom x = some a ∧ D.marking a ∧ ∀ y, D.atom y = some a → y = x

structure Clan (D : Data V A W) (g P : ℕ) where
  walks : Finset W
  Q : W → ℕ → ℕ → Prop
  many : P ≤ walks.card
  congestion : ∀ x, (walks.filter (fun w ↦ D.hit w x)).card ≤ 2*g
  terminal : ∀ w ∈ walks, 0 < D.len w ∧ D.nail (D.v w 0) ∧ D.nail (D.v w (D.len w))
  rule : ∀ w ∈ walks, ∀ U : Finset ℕ, 0 ∈ U → D.len w ∈ U →
    (∀ i ∈ U, i ≤ D.len w ∧ ∃ a, D.atPos w i a) →
      ∃ i ∈ U, ∃ j ∈ U, i < j ∧ (∀ k ∈ U, i < k → j ≤ k) ∧ Q w i j

structure Piece (W A : Type) where
  walk : W
  l : ℕ
  r : ℕ
  first : A
  last : A

def Piece.ends (p : Piece W A) : Finset A := {p.first,p.last}

def Piece.visits (p : Piece W A) (D : Data V A W) (x : V) :=
  ∃ i, p.l ≤ i ∧ i ≤ p.r ∧ D.v p.walk i = x

def Piece.good (p : Piece W A) {D : Data V A W} (C : Clan D g P) (B : Finset A) :=
  p.walk ∈ C.walks ∧ p.l < p.r ∧ p.r ≤ D.len p.walk ∧ C.Q p.walk p.l p.r ∧
  D.atPos p.walk p.l p.first ∧ D.atPos p.walk p.r p.last ∧
  ∀ i, p.l ≤ i → i ≤ p.r → ∀ a, D.atPos p.walk i a → a ∈ B

structure Chosen {D : Data V A W} (C : Fin t → Clan D g P) (B : Finset A)
    (η : Fin t → Fin M → Piece W A) : Prop where
  marked : ∀ a ∈ B, D.marking a
  count : B.card ≤ 2*t*M
  good : ∀ u k, (η u k).good (C u) B
  distinct : ∀ u, Function.Injective fun k ↦ (η u k).walk
  separate : ∀ u k v l, (u,k) ≠ (v,l) → Disjoint (η u k).ends (η v l).ends

def Marking : Prop :=
  ∀ {V A W : Type} {g m t : ℕ}, 2 ≤ g → t ≤ rules g →
    ∀ (D : Data V A W) (C : Fin t → Clan D g (budget g m)),
      ∃ B η, Chosen (M := pieces g m) C B η

/-- A radius-three neighborhood has at most seven indices, also on a cycle. -/
structure Axis (V A H : Type) (atom : V → Option A) where
  inc : A → Finset H
  degree : ∀ a, (inc a).card ≤ 2
  line : H → Set V
  cover : ∀ i, ∀ x ∈ line i, ∃ a, atom x = some a ∧ i ∈ inc a
  near : H → Finset H
  width : ∀ i, (near i).card ≤ 7
  assign : A → H

variable {atom : V → Option A}

def Axis.dirty (R : Axis V A H atom) (X : Finset V) :=
  X.biUnion fun v ↦ (atom v).elim ∅ R.inc

def Axis.close (R : Axis V A H atom) (X : Finset V) := (R.dirty X).biUnion R.near

def Axis.safe (R : Axis V A H atom) (X : Finset V) :=
  ∀ i, i ∉ R.dirty X →
    (∀ a, i ∈ R.inc a → ∀ x ∈ X, atom x ≠ some a) ∧ ∀ x ∈ X, x ∉ R.line i

def few [Fintype A] (R : Axis V A H atom) (S : Axis V A K atom) :=
  ∀ i j, (univ.filter fun a ↦ R.assign a = i ∧ S.assign a = j).card ≤ 5

def spoiled [Fintype A] (R : Axis V A H atom) (S : Axis V A K atom) (X : Finset V) :=
  univ.filter fun a ↦ R.assign a ∈ R.close X ∧ S.assign a ∈ S.close X

def Damage : Prop :=
  ∀ {V A W H K : Type} [Fintype A] {g m t : ℕ} {D : Data V A W}
    {C : Fin t → Clan D g (budget g m)} {B : Finset A} {η : Fin t → Fin (pieces g m) → Piece W A},
    Chosen C B η → ∀ (R : Axis V A H D.atom) (S : Axis V A K D.atom), few R S →
    ∀ X : Finset V, X.card ≤ m →
      (R.dirty X).card ≤ 2*X.card ∧ (S.dirty X).card ≤ 2*X.card ∧
      (spoiled R S X).card ≤ 5*(14*X.card)^2 ∧ R.safe X ∧ S.safe X ∧
      ∀ u, ∃ k, (∀ x ∈ X, ¬ (η u k).visits D x) ∧ Disjoint (η u k).ends (spoiled R S X)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns.Atoms
