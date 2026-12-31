import GeneralDeltaChallenges.PerimeterHue

/-! # Connected strip regions, ground and pair contacts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

variable {f : ℕ → Bool} {c : PairIndex J → ℕ → Bool}
    {C : Canvas a z s t A N f} {U : Schedule N u} {j : PairIndex J}

def base (s t : V → ℕ) (A : ℕ) (u : PairIndex J → ℕ) (i : PairIndex J) :=
  box s t 1 A (start u i) (stop u i)

def Hull : Prop :=
  ∀ {E V J : Type} (a z : E → V) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
    (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool), Canvas a z s t A N f → Schedule N u →
    ∀ i, (base s t A u i).Nonempty ∧ Tied a z (base s t A u i) ∧
      base s t A u i ⊆ zone (layer s A) (hue A u c s t) (some i)

def PairTie : Prop :=
  ∀ {E V J : Type} (a z : E → V) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
    (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool), Canvas a z s t A N f → Schedule N u →
    (∀ i, Cut A (f (u i)) (c i)) →
    ∀ i, Tied a z (zone (layer s A) (hue A u c s t) (some i))

def FreeTie : Prop :=
  ∀ {E V J : Type} (a z : E → V) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
    (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool), Canvas a z s t A N f → Schedule N u →
    (∀ i, Cut A (f (u i)) (c i)) →
    (zone (layer s A) (hue A u c s t) none).Nonempty ∧
      Tied a z (zone (layer s A) (hue A u c s t) none)

def Fill : Prop :=
  ∀ {E V J : Type} (a z : E → V) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
    (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool), Canvas a z s t A N f → Schedule N u →
    (∀ i, Cut A (f (u i)) (c i)) → Paint a z (layer s A) (hue A u c s t)

end GroupOptimization.GeneralDeltaIP.Perimeter
