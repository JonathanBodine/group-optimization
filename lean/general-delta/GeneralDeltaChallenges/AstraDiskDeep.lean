import GeneralDeltaChallenges.AstraDiskCompass

/-! # A single compression of the rural compass (8.16) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Paper.S3
open scoped Classical

namespace Extraction

/-- No preliminary edit. The two incidence configurations carry,
respectively, a stack with an input page and a rooted grid model
with ordinary paths from level 2n. -/
def Last {E : Type} [Fintype E] (U : Space E) (disk : Bool) (m : ℕ) :=
  ∃ (I C : Type) (_ : Fintype I) (_ : Fintype C) (W : Space I) (t : E → C)
    (S : Set I) (n : ℕ),
    CompressionOn t U W ∧ (∀ c, m < branchWidth (project U (t ⁻¹' {c})ᶜ)) ∧
    m+1 ≤ n ∧ Configured disk n W S ∧
    m < branchWidth (project W S) ∧ m < branchWidth (project W Sᶜ)

end Extraction

def DeepOrApex : Prop :=
  ∀ {E : ℕ → Type} [∀ i, Fintype (E i)] (U : ∀ i, Space (E i))
    (h : ℕ → ℕ), (∀ i, Extraction.Rural (U i) (h i)) →
    (∀ n : ℕ, ∃ N : ℕ, ∀ i ≥ N, n ≤ h i) →
    ∃ (s : ℕ → ℕ) (disk : Bool), StrictMono s ∧ ∀ m, Extraction.Last (U (s m)) disk m

end GroupOptimization.GeneralDeltaIP.Astra.Disk
