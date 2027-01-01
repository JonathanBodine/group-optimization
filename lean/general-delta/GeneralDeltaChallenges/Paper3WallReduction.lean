import GeneralDeltaChallenges.Paper3WallPlacement

/-!
# Theorem 3.21 — from a localized regular patch to a disk or levels

The finite version is uniform in the requested growth index. The
subsequence version fixes both Boolean choices and the edit budget
before quantifying over that index.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations DeviceClique
open scoped Classical

def Chosen {E : Type} [Fintype E] (U : Space E) (flip disk : Bool) (b m : ℕ) :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (T : Space I) (W : Space J)
    (n : ℕ) (S : Set J),
    WideRound (if flip then dual U else U) T b m ∧ WideRound T W b m ∧
    m ≤ n ∧ Configured disk n W S ∧
    m < branchWidth (project W S) ∧ m < branchWidth (project W Sᶜ)

def UniformWallReduction : Prop :=
  ∀ p a b : ℕ, ∃ B : ℕ, ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ {E : Type} [Fintype E] (U : Space E), Lacks p U → LocalizedPatch U a b n →
      ∃ flip disk, Chosen U flip disk B m

def SequenceReduction : Prop :=
  ∀ p a b : ℕ, ∀ {E : ℕ → Type} [∀ i, Fintype (E i)] (U : ∀ i, Space (E i))
    (side : ℕ → ℕ), (∀ i, Lacks p (U i)) → (∀ i, LocalizedPatch (U i) a b (side i)) →
    (∀ n : ℕ, ∃ N : ℕ, ∀ i ≥ N, n ≤ side i) →
    ∃ (s : ℕ → ℕ) (flip disk : Bool) (B : ℕ), StrictMono s ∧
      ∀ m, Chosen (U (s m)) flip disk B m

def FromLocalizedPatch : Prop := UniformWallReduction ∧ SequenceReduction

end GroupOptimization.GeneralDeltaIP.Paper.S3
