import GeneralDeltaChallenges.CubicBonus
import GeneralDeltaChallenges.BonusScheme
import GeneralDeltaChallenges.Farm

/-! # A bonus scheme for independent rounding choices at signed sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset Stable GroupSFM GroupSFM.Machine
open scoped Classical

variable {n s : ℕ}

def roundAt (y : Fin n → ℤ) (b : Fin n → Bool) (i : Fin n) : ℤ :=
  (y i + if b i then 1 else 0) / 2

def localBits (A : Placement n) (b : Fin n → Bool) (j : Fin 3) : Bool :=
  match A j with
  | none => false
  | some (i, a) => b i == a

def choice (A : Placement n) (y : Fin n → ℤ) (t : Cubic.Bits) (j : Fin 3) : ℤ :=
  (place A y j + if t j then 1 else 0) / 2

/-- An all-true requirement on a grounded position is impossible. -/
def dead (A : Placement n) (j : Fin Cubic.h) : Prop :=
  Cubic.goal j = true ∧ ∃ k, Cubic.incl j k ∧ A k = none

/-- A selected position violates the bonus if the sign of its literal
agrees with the input bit precisely when the goal is false. -/
def conflict (A : Placement n) (j : Fin Cubic.h) (x : Clause.Literal (Fin n)) : Prop :=
  ∃ k, Cubic.incl j k ∧ A k = some (x.1, if Cubic.goal j then !x.2 else x.2)

def layerScheme (A : Fin s → Placement n) (w : Fin s → Fin Cubic.h → ℤ) :
    Bonus.Scheme n (s * Cubic.h) where
  reward u :=
    let (i, j) := finProdFinEquiv.symm u
    if dead (A i) j then 0 else w i j
  forbid u :=
    let (i, j) := finProdFinEquiv.symm u
    conflict (A i) j

def LayerBonus : Prop :=
  ∀ {n s r : ℕ} (A : Fin s → Placement n) (w : Fin s → Fin Cubic.h → ℤ),
    (∃ M : Matrix (Fin (s * 3)) (Fin n) ℤ,
      Clause.Packing (Gain.Reading.physical M) r ∧
      ∀ i, Terminals.Placed (Terminals.rows M i) (A i)) →
    (∀ i j, 0 ≤ w i j) →
    (∀ u, 0 ≤ (layerScheme A w).reward u) ∧ Bonus.Packable (layerScheme A w) r ∧
    ∀ b, Bonus.score (layerScheme A w) b =
      ∑ i, ∑ j, if Cubic.earns (localBits (A i) b) j then w i j else 0

def LayerBonusCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n s : Ω → ℕ}
    {A : ∀ u, Fin (s u) → Placement (n u)} {w : ∀ u, Fin (s u) → Fin Cubic.h → ℤ},
    SP E (fun u ↦ .idx (n u)) → SP E (fun u ↦ .idx (s u)) →
    SP E (fun u ↦ .vec (s u) fun i ↦ .integerMatrix (Terminals.pathMatrix (A u i))) →
    SP E (fun u ↦ .vec (s u) fun i ↦ .integerVector (w u i)) →
    SP E (fun u ↦ (layerScheme (A u) (w u)).input)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
