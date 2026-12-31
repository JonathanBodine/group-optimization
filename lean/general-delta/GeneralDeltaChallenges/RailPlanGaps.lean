import GeneralDeltaChallenges.RailPlan

/-! # Choosing the middle zero between two ones -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

def bits (a : Fin 3) : ZMod 2 := ![1,0,1] a

def changes {m n : ℕ} (g : Fin m → Gap n) (r : Fin m → Bits Bool) :=
  ∃ u : Fin 3 → Fin m × Bool, StrictMono (fun i ↦ tip (g (u i).1) (u i).2) ∧
    ∀ i, r (u i).1 (u i).2 = bits i

def Alternate : Prop :=
  ∀ {n : ℕ} (g : Fin 3 → Gap n) (r : Fin 3 → Bits Bool), Injective g →
    (∀ i, r i false ≠ r i true) →
    (∀ i j a b, tip (g i) a = tip (g j) b → r i a = r j b) → changes g r

def Twice : Prop :=
  ∀ {n : ℕ} (g : Fin 2 → Gap n) (r : Bits Bool), (∀ a b, tip (g 0) a ≠ tip (g 1) b) →
    r false ≠ r true → changes g (fun _ ↦ r)

def axis (T : Arm → Arm → Prop) (a b : Fin 3) := T (a,false) (b,false)

structure Positions (g : Fin 4 → Fin 3 → Gap n) (D L : Bits Arm) : Prop where
  rows : ∀ i, Injective (g i)
  apart : ∀ i j, i ≠ j → ∀ a b, ends g i a ≠ ends g j b
  consistent : ∀ i a b, ends g i a = ends g i b → D a = D b ∧ L a = L b

def see (g : Fin 4 → Fin 3 → Gap n) (x : Spot Arm) := ends g x.1 x.2

def lowerPlan (T : Arm → Arm → Prop) (a : Fin 3) (D L : Bits Arm)
    (g : Fin 4 → Fin 3 → Gap n) (k : ℕ) :=
  ∃ u : Lower k, Located T u (a,false) ∧ StrictMono (see g ∘ u.target) ∧
    Solves (fun _ ↦ D) (fun _ ↦ L) u stripe

def Unequal : Prop :=
  ∀ {n : ℕ} (T : Arm → Arm → Prop) (a : Fin 3) (D L : Bits Arm)
    (g : Fin 4 → Fin 3 → Gap n), Positions g D L → (∀ x, T (a,x) (a,false)) →
    derivativeAt L a ≠ 0 → lowerPlan T a D L g 0

end GroupOptimization.GeneralDeltaIP.RailPlan
