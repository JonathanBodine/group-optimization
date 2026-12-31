import GeneralDeltaChallenges.TableCluster

/-! # A common chart for a finite family of cluster tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableCluster

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut

variable {E I W J : Type} {U : Space E} {p : I → E} {P S T A B X Y : Set E}
    {k m n : ℕ} {s : W → Set E} {L D : Set W} {i : W} {f : Chart I E}

def checked (P : Set E) (s : W → Set E) (D : Set W) :=
  P ∪ ⋃ i ∈ Dᶜ, s i

def desired (L : Set W) (i : W) : Option W := if i ∈ L then some i else none

def Assigned (s : W → Set E) (L D : Set W) (t : E → Option W) :=
  ∀ i, i ∉ D → ∀ e ∈ s i, t e = desired L i

def PivotSpan : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (p : I → E) (f : Chart I E) (P : Set E),
    Identity p f → Set.range p ⊆ P → Spans (LinearMap.range f) P

def OneTest : Prop :=
  ∀ {E I W : Type} [Fintype E] [Fintype I] [Fintype W]
    (p : I → E) (f : Chart I E) (P : Set E) (s : W → Set E) (L : Set W) (k : ℕ),
    Identity p f → Set.range p ⊆ P → Layout P s → Bounded (LinearMap.range f) P s L k →
      ∃ (D : Set W) (t : E → Option W) (g : Chart I E),
        D.ncard ≤ 2*k ∧ Assigned s L D t ∧ Identity p g ∧ loss f g ≤ 4*k ∧
          ∀ i e, e ∈ checked P s D → t (p i) ≠ t e → entry g i e = 0

def AllTests : Prop :=
  ∀ {E I W J : Type} [Fintype E] [Fintype I] [Fintype W] [Fintype J]
    (p : I → E) (f : Chart I E) (P : Set E)
    (s : J → W → Set E) (L : J → Set W) (k : ℕ),
    Identity p f → Set.range p ⊆ P → (∀ j, Layout P (s j)) →
    (∀ j, Bounded (LinearMap.range f) P (s j) (L j) k) →
      ∃ (D : J → Set W) (t : E → J → Option W) (g : Chart I E),
        Identity p g ∧ loss f g ≤ mergeBudget (4*k) (Fintype.card J) ∧
        (∀ i, ∀ e ∈ P, entry g i e ≠ 0 → t (p i) = t e) ∧
        (∀ j, (D j).ncard ≤ 2*k) ∧
        ∀ j i, i ∉ D j → ∀ e ∈ s j i, ∀ r, entry g r e ≠ 0 →
          t (p r) j = desired (L j) i

end GroupOptimization.GeneralDeltaIP.TableCluster
