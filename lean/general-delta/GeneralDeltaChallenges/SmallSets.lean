import GeneralDeltaChallenges.Numbering

/-! # Bounded subsets in the order of a fixed enumeration

Decode the index as a tuple of K slots. Each slot either names one
element or uses the final index to contribute no element.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {W : Type} (L : Numbering W)

def slot (i : Fin (L.n+1)) : Finset W :=
  if h : i.val < L.n then {L.e ⟨i.val,h⟩} else ∅

def smallSet : (K : ℕ) → Fin ((L.n+1)^K) → Finset W
  | 0, _ => ∅
  | K+1, a =>
    let p : Fin ((L.n+1)^K) × Fin (L.n+1) := finProdFinEquiv.symm a
    smallSet K p.1 ∪ slot L p.2

def SmallSets : Prop :=
  ∀ {W : Type} (L : Numbering W) (K : ℕ),
    (∀ a, (smallSet L K a).card ≤ K) ∧
    ∀ S : Finset W, S.card ≤ K → ∃ a, smallSet L K a = S

end GroupOptimization.GeneralDeltaIP.Stable
