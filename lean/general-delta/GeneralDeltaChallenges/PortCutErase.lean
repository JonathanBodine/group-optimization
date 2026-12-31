import GeneralDeltaChallenges.TableParts

/-! # Erasing the two off-diagonal rectangles of a pivot chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Mark Replication

variable {E F V I J W H : Type} {T : Relations.Rel F V} {k m n b : ℕ}
    {P S L R D : Set E} {p : I → E} {f g : Chart I E}
    {own : V → W} {X B : Set W} {Y : Set V} {A C : Set (F ⊕ V)}

def cross (p : I → E) (f : Chart I E) (L : Set E) :=
  ((mask L).comp f).comp (mask (p ⁻¹' L)ᶜ)

def rectified (p : I → E) (f : Chart I E) (L R : Set E) :=
  f - (cross p f L + cross p f R)

def CrossRank : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (p : I → E) (f : Chart I E) (L : Set E),
    Identity p f →
      finrank (ZMod 2) (LinearMap.range (cross p f L)) + (p ⁻¹' L).ncard ≤ rk (LinearMap.range f) L

def EraseCost : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (p : I → E) (f : Chart I E) (L R : Set E) (m : ℕ),
    Identity p f → Set.range p ⊆ L ∪ R →
    rk (LinearMap.range f) L + rk (LinearMap.range f) R ≤ finrank (ZMod 2) (LinearMap.range f) + m →
      loss f (rectified p f L R) ≤ m

def EraseEntries : Prop :=
  ∀ {E I : Type} (p : I → E) (f : Chart I E) (L R : Set E), Identity p f → Disjoint L R →
    Identity p (rectified p f L R) ∧
    ∀ i e, entry (rectified p f L R) i e ≠ 0 →
      entry f i e ≠ 0 ∧ (e ∈ L → p i ∈ L) ∧ (e ∈ R → p i ∈ R)

end GroupOptimization.GeneralDeltaIP.PortCut
