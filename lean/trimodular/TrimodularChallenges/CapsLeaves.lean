module

public import TrimodularChallenges.CapsSpokes
public import TrimodularChallenges.Thin

/-! # Four private leaves and three covering rows · Claim 7.F and Lemma 7.2 -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset
open scoped Classical

def FourPrivateLeaves : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes → A.AllLinked →
    (∀ (S : Finset A.ι), ∀ p ∈ A.I, S ⊆ A.I → p ∉ S → S.card = 4 →
      (∀ i ∈ S, ∃ a, A.Spoke S p i a) →
      ((∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ A.Hit {p,i,j}) ∧ A.Cap (insert p S)) ∨
        ∃ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, j ≠ k → (A.Hit {p,j,k} ↔ j = i ∨ k = i)) ∧
    ∀ S, A.Ordinary S → 5 ≤ S.card → ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ a, A.FreeRow a → A.Through a i → A.Through a j →
        ∀ k ∈ S, ∀ x ∈ A.liftsAt k, -(A.F *ᵥ x) a = if k = i ∨ k = j then 2/3 else -1/3

def SiteSystem.CoveringThree (A : SiteSystem) (R : Fin 3 → A.κ) : Prop :=
  (∀ t, A.FreeRow (R t)) ∧ ∀ i ∈ A.I, ∃ t, A.Through (R t) i

/-- For every display of a minimizing height. Only the residue exclusion
on rays is assumed. Distinct slots of R may hold the same row. -/
def ThreeFreeRows : Prop :=
  ∀ B : ℝ, ∃ d : ℕ, ∀ (A : SiteSystem) (H Y : Fin A.n → ℤ),
    MassRows A.D A.F A.γ →
    (∀ r, PrimitiveExtremeRay A.D r → ¬ TargetResidue A.γ r) →
    H = ∑ i ∈ A.I, A.D.row i → HeightCandidate A.D A.γ H →
    (∀ c, HeightCandidate A.D A.γ c → H ⬝ᵥ Y ≤ c ⬝ᵥ Y) →
    (∀ i, 1 ≤ (A.D *ᵥ Y) i ∧ ((A.D *ᵥ Y) i : ℝ) ≤ B) →
    (∀ a, |(A.F *ᵥ realVec Y) a| ≤ B) →
    (∀ R, A.CoveringThree R →
      (A.I.filter fun i ↦ ∃ s t, s ≠ t ∧ A.Through (R s) i ∧ A.Through (R t) i).card ≤ d) ∧
    (2 * d < A.I.card →
      (∀ a b, A.FreeRow a → A.FreeRow b → ¬ ∀ i ∈ A.I, A.Through a i ∨ A.Through b i) ∧
      ∀ R, A.CoveringThree R → ∀ t, ∃ i ∈ A.I, A.Through (R t) i ∧
        ∀ s, s ≠ t → ¬ A.Through (R s) i)

end GroupOptimization.TrimodularIP
