module

public import TrimodularChallenges.CapsSpokes

/-! # The five-site cap and absence of marked triples · Claims 7.G and 7.H -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Filter Finset

def EventualFiveSiteCap : Prop :=
  ∀ A : ℕ → SiteSystem, (∀ t, (A t).GloballyMinimizing) → (∀ t, (A t).AllLinked) →
    Tendsto (fun t ↦ (A t).Wstar) atTop atTop →
    ∀ᶠ t in atTop, ∃ S, (A t).Cap S ∧ S.card = 5

/-- The labels and pair witnesses of the ordinary maximum cap are
constructed in the conclusion. The absence of marks concerns all sites. -/
def AbsenceOfMarkedTriples : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes → A.AllLinked →
    ∀ S, A.Ordinary S → 5 ≤ S.card → (∀ T, A.Cap T → T.card ≤ S.card) →
    (∃ L : A.ι → Finset A.ι,
      (∀ x ∈ A.I, (L x).Nonempty ∧ L x ⊆ S ∧ (L x).card ≤ 2) ∧
      (∀ i ∈ S, L i = {i}) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ a, A.FreeRow a ∧
        ∀ x ∈ A.I, A.Through a x ↔ i ∈ L x ∨ j ∈ L x) ∧
    ∀ T ⊆ A.I, ¬ A.Marked T

end GroupOptimization.TrimodularIP
