import GeneralDeltaChallenges.Regularity

/-! # Nonregular layers of flags

We keep the original labels in a layer. The endpoints A ⊆ B are subsets of
the original ground set. The space on B ∖ A is obtained by restricting to B
and contracting A. See 2adcffdd0703a29d(2).
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary

variable {K ι : Type} [Field K]

/-- Force the coordinates in A to vanish and read the coordinates in B ∖ A. -/
def grade (U : Submodule K (ι → K)) (A B : Set ι) : Submodule K (↥(B \ A) → K) :=
  project (U ⊓ LinearMap.ker (restrictCoords K A)) (B \ A)

open scoped Classical

/-- A monotone family F is sampled at indices 0 through k. Repetitions are
allowed, and an empty layer contributes zero. -/
def bad (U : Submodule (ZMod 2) (ι → ZMod 2)) (F : ℕ → Set ι) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun i ↦ ¬ Regular (grade U (F i) (F (i+1)))

def counts (U : Submodule (ZMod 2) (ι → ZMod 2)) : Set ℕ :=
  {t | ∃ (k : ℕ) (F : ℕ → Set ι), 1 ≤ k ∧ Monotone F ∧ F 0 = ∅ ∧ F k = Set.univ ∧
    (bad U F k).card = t}

/-- The maximum number of nonregular graded minors of a single flag. -/
def nonregularity (U : Submodule (ZMod 2) (ι → ZMod 2)) : ℕ := sSup (counts U)

end GroupOptimization.GeneralDeltaIP.Flag
