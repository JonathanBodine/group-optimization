import GeneralDeltaChallenges.PerimeterCanvas

/-! # Assigning each end row to ground or a strip -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

variable {f : ℕ → Bool} {c : PairIndex J → ℕ → Bool}

def chosen (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool) (i : PairIndex J)
    (s t : ℕ) :=
  body u i t ∨ (t = u i ∧ c i s ≠ i.2)

def hue (A : ℕ) (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool)
    (s t : V → ℕ) (v : V) : Option (PairIndex J) :=
  if h : s v ≤ A ∧ ∃ i, chosen u c i (s v) (t v) then some h.2.choose else none

def Cut (A : ℕ) (f : Bool) (c : ℕ → Bool) :=
  (∀ x, 1 ≤ x → x ≤ A → c x = false) ∨
  ∃ k, k+2 ≤ A ∧ ∀ x, 1 ≤ x → x ≤ A → c x = if x ≤ k then f else !f

def HueEq : Prop :=
  ∀ {J V : Type} (N A : ℕ) (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool)
    (s t : V → ℕ), Schedule N u → ∀ v i,
    hue A u c s t v = some i ↔ s v ≤ A ∧ chosen u c i (s v) (t v)

def EndHue : Prop :=
  ∀ {J V : Type} (N A : ℕ) (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool)
    (s t : V → ℕ), Schedule N u → ∀ v i, s v ≤ A → t v = u i →
      hue A u c s t v = if c i (s v) = i.2 then none else some i

def ExitRow : Prop :=
  ∀ {E V J : Type} (a z : E → V) (N A : ℕ) (s t : V → ℕ) (f : ℕ → Bool)
    (u : PairIndex J → ℕ) (c : PairIndex J → ℕ → Bool), Canvas a z s t A N f → Schedule N u →
    ∀ i, Cut A (f (u i)) (c i) → ∀ v, s v ≤ A → t v = u i → ∀ w : Bits V,
    let S := zone (layer s A) (hue A u c s t) (hue A u c s t v)
    (∀ e, a e ∈ S → z e ∈ S → w (a e) = w (z e)) →
      ∃ y ∈ S, w v = w y ∧ s y ≤ A ∧ t y = nextRow (u i) (c i (s v))

end GroupOptimization.GeneralDeltaIP.Perimeter
