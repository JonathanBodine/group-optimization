import GeneralDeltaChallenges.CubeDegree
import GeneralDeltaChallenges.ProtectValue
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Finset.SDiff

/-! # Mixed differences of bounded-degree Boolean functions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V I K : Type} [DecidableEq V] [DecidableEq I] [AddCommGroup K]

def alternating (J : Finset I) (g : Finset I → K) : K :=
  ∑ A ∈ J.powerset, (-1 : ℤ)^A.card • g A

/-- Difference by removing a selection of slots from a common anchor. -/
def sieve (f : Finset V → K) (J : Finset I) (B : Finset V) (D : I → Finset V) : K :=
  alternating J (fun A => f (B \ A.biUnion D))

def Apart (J : Finset I) (D : I → Finset V) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j)

def top [Fintype I] (f : Finset V → K) (D : I → Finset V) : K :=
  sieve f univ (univ.biUnion D) D

def ExtraSlot : Prop :=
  ∀ {V I K : Type} [DecidableEq V] [DecidableEq I] [AddCommGroup K]
    {d : ℕ} {f : Finset V → K} {B : Finset V} {J : Finset I} {D : I → Finset V},
    Degree d f → d < J.card → Apart J D → sieve f J B D = 0

def AnchorFree : Prop :=
  ∀ {V I K : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [AddCommGroup K]
    {f : Finset V → K} {B : Finset V} {D : I → Finset V},
    Degree (Fintype.card I) f → Apart univ D → (∀ i, D i ⊆ B) →
    sieve f univ B D = top f D

/-- The extension outside disjoint subslots only uses their intersections with the given domains. -/
def TopAdditive : Prop :=
  ∀ {V I K : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [AddCommGroup K]
    {f : Finset V → K} {D : I → Finset V}, Degree (Fintype.card I) f → Apart univ D →
    SeparateSum (fun X => top f (fun i => D i ∩ X i))

end GroupOptimization.GeneralDeltaIP.PolyHit
