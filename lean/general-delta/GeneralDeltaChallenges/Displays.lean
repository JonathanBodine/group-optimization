import GeneralDeltaChallenges.Regions

/-!
# Local displays of circuits meeting a region

Only the ability to lift disjoint solutions and read active coordinates
is relevant for packing. The three kinds of display can use different
numbers of auxiliary vertices and occurrences.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain Matrix
open scoped Classical

variable {n : ℕ} (k : ℕ) (P : (Fin n → ℝ) → Prop)

/-- A live set in the graph of consecutive arcs is charged to active
coordinates. Several arcs may be charged to the same coordinate. -/
def GraphDisplay : Prop :=
  ∃ (a : ℕ) (D : Digraph (Fin a)) (tag : Fin a → Fin n), Limit (Live D) k ∧
    ∀ y, P y → ∃ S : Finset (Fin a), Live D S ∧ ∀ j ∈ S, y (tag j) ≠ 0

/-- At rank at most five, the readings of a signed column on
independent rows give at most 3^5 oriented types.
Admissible supports are closed under replacing a type by another copy. -/
def TypeDisplay : Prop :=
  ∃ (a : ℕ) (τ : Fin a → Fin 243) (Q : Finset (Fin a) → Prop) (tag : Fin a → Fin n),
    Limit Q k ∧ (∀ S, Q S → ∀ R, S.image τ ⊆ R.image τ → Q R) ∧
    ∀ y, P y → ∃ S, Q S ∧ ∀ j ∈ S, y (tag j) ≠ 0

/-- Occurrences can be edges or whole triples. Each difference on a
single occurrence is controlled by one coordinate of the lift. -/
def OrderDisplay : Prop :=
  ∃ (a b : ℕ) (_ : Preorder (Fin a)) (occ : Fin b → Finset (Fin a))
    (tag : Fin b → Fin a → Fin a → Fin n),
    CutLimit occ (k+1) ∧ Extremes (Fin a) (k+1) ∧
    ∀ y, P y → ∃ g : Fin a → ℤ, Increases g ∧
      ∀ e, ∀ i ∈ occ e, ∀ j ∈ occ e, (g j : ℝ) - g i ≤ |y (tag e i j)|

/-- First discard exceptional incident sides. There are at most k of
them and each side contributes at most three trace coordinates. -/
def LocalDisplay : Prop :=
  ∃ Z : Finset (Fin n), Z.card ≤ 3*k ∧
    let Q := fun y ↦ P y ∧ ∀ j ∈ Z, y j = 0
    GraphDisplay k Q ∨ TypeDisplay k Q ∨ OrderDisplay k Q

def LimitedLoad (P : (Fin n → ℝ) → Prop) (L B : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (g : ι → Fin n → ℝ) (w : ι → ℝ), (∀ i, P (g i)) →
    (∀ i, 0 ≤ w i) → (∀ i j, g i j = 0 ∨ |g i j| = 1) →
    (∀ j, (∑ i, if g i j = 0 then 0 else w i) ≤ L) → (∑ i, w i) ≤ B

def DisplayPacking : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ {n : ℕ} (P : (Fin n → ℝ) → Prop),
    LocalDisplay k P → LimitedLoad P (2 * ((k : ℝ) + 1)) b

variable {N h e : ℕ}

def LocalCircuit (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (π : Fin N → Fin n) (F : Finset (Fin N)) (R : Finset (Finset (Fin N)))
    (B : Finset (Fin N)) (y : Fin n → ℝ) : Prop :=
  realMatrix E *ᵥ y = 0 ∧ Central R B (active π y) ∧
    ∃ x, PositiveCircuit T F x ∧ y ∘ π = realGain x

/-- What remains to be obtained from the signed tree for positive
packing. Only limits on integral packings occur in the local data. -/
def RegionDisplays : Prop :=
  ∀ {N h k : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)),
    T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row → PackLimit T F k →
    ∃ (n e : ℕ) (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n)
      (R : Finset (Finset (Fin N))), Coupled T E π ∧ univ ∈ R ∧
      ∀ B ∈ R, (∃ J, J.card ≤ 3 ∧ Separated T E π B J) ∧
        LocalDisplay k (LocalCircuit T E π F R B)

def PositiveReduction : Prop := RegionDisplays → PositivePacking

end GroupOptimization.GeneralDeltaIP.Packing
