module

public import TrimodularChallenges.CapsSpokes
public import TrimodularChallenges.Shift

/-! # Claim 7.E · Removing a marked triple -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset

/-- The three private spokes suffice, since a simultaneous minimizing
lift selection for them can be constructed. The origin map preserves
all hit sets and identifies the physical slacks and lattice. -/
def RemovingMarkedTriple : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes → A.AllLinked →
    ∀ T, A.Marked T → ∀ p ∈ A.I, p ∉ T → (∀ i ∈ T, ∃ a, A.Spoke T p i a) →
    ∃ v, v ≠ 0 ∧ InQ3 A.D A.F v ∧
      (∀ y, InQ3 A.D A.F (v+y) → InQ3 A.D A.F (v-y) → y = 0) ∧
      (∑ i ∈ A.I, (realMat A.D *ᵥ v) i) = 0 ∧
    ∃ B : SiteSystem, B.Local ∧ B.Excludes ∧ ∃ m : A.OriginMap B v,
      (∃ T', m.Correspond T T' ∧ ¬ B.Marked T') ∧
      ∀ a, A.FreeRow a → (¬ ∀ i ∈ T, A.Through a i) →
        ∃ b, B.FreeRow b ∧ (∀ y, B.center b y = A.center a (m.L y)) ∧
          ∀ i : A.I, A.Through a i ↔ B.Through b (m.e i)

end GroupOptimization.TrimodularIP
