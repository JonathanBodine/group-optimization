import GeneralDeltaChallenges.Main
import GroupOptimization.Minimization.Programs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-! # A fixed bonus basis for a partial supermodular table on three bits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset GroupSFM.Machine
open scoped Classical

namespace Cubic

abbrev Bits := Fin 3 → Bool

def hamming (t b : Bits) : ℤ := ∑ i, if t i = b i then 0 else 1

def extend (D : Bits → Prop) (w : Bits → ℤ) (H : ℤ) (t : Bits) : ℤ :=
  if h : (univ.filter D).Nonempty then
    (univ.filter D).sup' h (fun b ↦ w b - H * hamming t b)
  else 0

/-- Three signed pairs of singletons, three positive pairs, and two triples. -/
abbrev h := 11

def incl (j : Fin h) (i : Fin 3) : Prop :=
  ![i = 0, i = 0, i = 1, i = 1, i = 2, i = 2,
    i ≠ 2, i ≠ 1, i ≠ 0, True, True] j

def goal : Fin h → Bool :=
  ![true, false, true, false, true, false, true, true, true, true, false]

def earns (t : Bits) (j : Fin h) := ∀ i, incl j i → t i = goal j

def table (k : ℤ) (a : Fin h → ℤ) (t : Bits) :=
  k + ∑ j, if earns t j then a j else 0

def triple (q : Bits → ℤ) :=
  q ![true,true,true] - q ![true,true,false] - q ![true,false,true] - q ![false,true,true] +
    q ![true,false,false] + q ![false,true,false] + q ![false,false,true] - q ![false,false,false]

def down (q : Bits → ℤ) := max (-triple q) 0

def linear (q : Bits → ℤ) (i : Fin 3) :=
  q (fun j ↦ decide (j = i)) - q ![false,false,false] + down q

def pair (q : Bits → ℤ) (i j : Fin 3) :=
  q (fun k ↦ decide (k = i ∨ k = j)) + q ![false,false,false] -
    q (fun k ↦ decide (k = i)) - q (fun k ↦ decide (k = j)) - down q

def offset (q : Bits → ℤ) :=
  q ![false,false,false] - down q - max (-linear q 0) 0 -
    max (-linear q 1) 0 - max (-linear q 2) 0

def weights (q : Bits → ℤ) : Fin h → ℤ :=
  ![max (linear q 0) 0, max (-linear q 0) 0, max (linear q 1) 0, max (-linear q 1) 0,
    max (linear q 2) 0, max (-linear q 2) 0, pair q 0 1, pair q 0 2, pair q 1 2,
    max (triple q) 0, down q]

end Cubic

open GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic

def CubicBonus : Prop :=
  ∀ (D : Bits → Prop) (w : Bits → ℤ) (H : ℤ), (∃ t, D t) → 0 ≤ H →
    (∀ a b, D a → D b → D (a ⊓ b) ∧ D (a ⊔ b) ∧ w a + w b ≤ w (a ⊓ b) + w (a ⊔ b)) →
    let q := extend D w H
    (∀ a b, q a + q b ≤ q (a ⊓ b) + q (a ⊔ b)) ∧
    (∀ B : ℤ, (∀ t, D t → |w t| ≤ B) →
      (2 * B ≤ H → ∀ t, D t → q t = w t) ∧ (∀ t, ¬ D t → q t ≤ B - H)) ∧
    (∀ j, 0 ≤ weights q j) ∧ (∀ t, q t = table (offset q) (weights q) t)

def CubicBonusCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {D : Ω → Bits → Prop} {w : Ω → Bits → ℤ} {H : Ω → ℤ},
    (∀ b, SP E (fun i ↦ .bit (decide (D i b)))) →
    (∀ b, SP E (fun i ↦ .rat (w i b))) → SP E (fun i ↦ .rat (H i)) →
    let q := fun i ↦ extend (D i) (w i) (H i)
    SP E (fun i ↦ .rat (offset (q i))) ∧ ∀ j, SP E (fun i ↦ .rat (weights (q i) j))

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
