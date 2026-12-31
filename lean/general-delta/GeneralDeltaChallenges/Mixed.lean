import GeneralDeltaChallenges.Parallel
import GeneralDeltaChallenges.Wings

/-! # Arbitrary gain rank with a private TU core, signed flows and signed potentials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open Gain

/-- All regular summands can be put into a private block without any
active sites. Both the private presentation and the center can have
redundant rows and empty index sets. -/
def WingFamily (s : ℕ) : Family := fun N X ↦
  ∃ (h r : ℕ) (I : Type) (_ : Fintype I) (M : Matrix (Fin h) (Fin N) ℤ)
    (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P),
    (lift D.links).Pack univ s ∧ X = Cap.rowSpace M ⊔ Cap.rowSpace P

def WingCopies : Prop := ∀ s, CopyClosed (WingFamily s)
def WingRestriction : Prop := ∀ s, RestrictClosed (WingFamily s)
def WingRegular : Prop := ∀ s N X, TUFamily N X → WingFamily s N X

def Mixed (s q : ℕ) := Parallel (WingFamily s) (PureAny q)

def MixedCopies : Prop := ∀ s q, CopyClosed (Mixed s q)
def MixedRestriction : Prop := ∀ s q, RestrictClosed (Mixed s q)

def WordPins : Prop :=
  ∀ s q c, ∃ R K : ℕ, ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits (Mixed s q) T →
    T *ᵥ (1 : Fin N → ℤ) = 0 → PackLimit T univ c →
      ∃ Z : Finset (Fin N), Z.card ≤ K ∧ Fits (Potential q R) (restrictCols (univ \ Z) T)

def WordPinReduction : Prop := WingPin → WordPins

def MixedPinning : Prop := WingPin → ∀ s q c, ∃ R, Pinned (Mixed s q) (Potential q R) c

def MixedSplitting : Prop := ∀ s q a d : ℕ, 0 < d → ClassSplitting (Mixed s q) a d

def MixedReduction : Prop := WingPin → MixedSplitting

def FeedbackSplitting : Prop := PhysicalFeedback → MixedSplitting

end GroupOptimization.GeneralDeltaIP.Flow
