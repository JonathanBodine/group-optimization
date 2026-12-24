module

public import TrimodularChallenges.PropagationMasks

/-! # Lemma 6.5 (lem:triple) · Propagation of universal hits -/

@[expose] public section
namespace GroupOptimization.TrimodularIP
open scoped Classical

/-- A single row works for every third site forming a marked triple. -/
def SiteSystem.Spans (A : SiteSystem) (k : A.κ) (i j : A.ι) : Prop :=
  A.Universal (A.center k) i ∧ A.Universal (A.center k) j ∧
    ∀ a, A.Marked {i,j,a} → A.Universal (A.center k) a

def UniversalHitPropagation : Prop :=
  ∀ A : SiteSystem, A.Local → A.NoTwo → ∀ i ∈ A.I, ∀ j ∈ A.I, ∀ a ∈ A.I,
    A.Marked {i,j,a} →
    (∀ P, A.CenteredPair P i j → ∃ k, A.Spans k i j) ∧
    (∀ k, A.Free (A.center k) → A.Universal (A.center k) i → A.Universal (A.center k) j →
      A.Spans k i j) ∧
    (∀ k l, A.Certifies (A.center k - A.center l) i j → A.Spans k i j) ∧
    ∀ k, A.Universal (A.center k) i → A.Universal (A.center k) j → A.Certificate i a →
      A.Universal (A.center k) a

end GroupOptimization.TrimodularIP
