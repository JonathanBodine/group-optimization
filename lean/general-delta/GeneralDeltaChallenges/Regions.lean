import GeneralDeltaChallenges.TracePacking
import GeneralDeltaChallenges.TypePacking
import GeneralDeltaChallenges.HeightPacking

/-!
# Distributing a packing among regions

A region contains some supports, is crossed by others, and misses
the remaining ones. For a tree these regions may be the descendant
label sets and the whole ground set. The abstract reduction does not
need laminarity.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Finset Gain
open scoped Classical

variable {V : Type} [DecidableEq V]

def Crosses (S B : Finset V) : Prop := (S ∩ B).Nonempty ∧ ¬ S ⊆ B

def Central (R : Finset (Finset V)) (B S : Finset V) : Prop :=
  S ⊆ B ∧ ∀ A ∈ R, A ⊂ B → ¬ S ⊆ A

def RegionCover : Prop :=
  ∀ {V ι : Type} [DecidableEq V] [Fintype V] [Fintype ι] {k : ℕ}
    (R : Finset (Finset V)) (f : ι → Finset V), univ ∈ R →
    (∀ i, (f i).Nonempty) → Limit (fun S ↦ ∃ i, f i = S) k →
    ∃ C ⊆ R, C.card ≤ k ∧ ∀ i, ∃ B ∈ C, Crosses (f i) B ∨ Central R B (f i)

variable {N n h e : ℕ}

/-- Which original labels carry nonzero entries of a lifted vector. -/
def active (π : Fin N → Fin n) (y : Fin n → ℝ) : Finset (Fin N) :=
  univ.filter (fun i ↦ y (π i) ≠ 0)

/-- Vanishing of at most three boundary coordinates allows restriction
of the projected vector to the region without leaving the kernel. -/
def Separated (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (π : Fin N → Fin n) (B : Finset (Fin N)) (J : Finset (Fin n)) : Prop :=
  ∀ y : Fin n → ℝ, realMatrix E *ᵥ y = 0 → (∀ j ∈ J, y j = 0) →
    realMatrix T *ᵥ (fun i ↦ if i ∈ B then y (π i) else 0) = 0

def CrossWitness : Prop :=
  ∀ {N h n e : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (π : Fin N → Fin n) (F B : Finset (Fin N)) (J : Finset (Fin n)),
    Separated T E π B J → ∀ (x : Fin N → ℤ) (y : Fin n → ℝ),
      PositiveCircuit T F x → realMatrix E *ᵥ y = 0 → y ∘ π = realGain x →
      Crosses (active π y) B → ∃ j ∈ J, y j ≠ 0

end GroupOptimization.GeneralDeltaIP.Packing
