import GeneralDeltaChallenges.FarmRound

/-! # One private pricing table for each rounding cube -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset
open scoped Classical

open Stable GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic Matrix GroupSFM GroupSFM.Machine

def SelCode (select : Site.Selector) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n k : Ω → ℕ}
    {D : ∀ i, Site (n i) (k i)} {h : Ω → Fin 3 → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (D i).input) → BitData src (fun i ↦ .integerVector (h i)) →
    (∀ i, (D i).Valid) → BitData src (fun i ↦ (select (D i) (h i)).input)

namespace Cube

variable {n s : ℕ} (F : Farm n s) (select : Site.Selector) (y : Fin n → ℤ)

def entry (i : Fin s) (t : Bits) :=
  select (F.site i) (choice (F.path i) y t)

def live (i : Fin s) (t : Bits) := (entry F select y i t).yes = true

def raw (i : Fin s) (t : Bits) := (F.site i).w ⬝ᵥ (entry F select y i t).x

def fee := 2 * (∑ i, budget (F.site i).w) + 1

def curve (i : Fin s) := Cubic.extend (live F select y i) (raw F select y i) (fee F)

def scheme := layerScheme F.path (fun i ↦ weights (curve F select y i))

def ready (b : Fin n → Bool) := ∀ i, live F select y i (localBits (F.path i) b)

def word (b : Fin n → Bool) := F.baseline select (roundAt y b)

def total (b : Fin n → Bool) := ∑ i, curve F select y i (localBits (F.path i) b)

end Cube

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
