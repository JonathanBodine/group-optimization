import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Splitting

/-! # Nonregular layers of flags

We keep the original labels in a layer. The endpoints A ⊆ B are subsets of
the original ground set. The space on B ∖ A is obtained by restricting to B
and contracting A.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flag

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

end GroupOptimization.DeltaModularIP.Shared.Flag

end

/-! # Regular shores at bounded cut order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flag

open Finset Matrix Module Binary
open scoped Classical

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- Both natural minors on the same shore are regular. Order is tested separately. -/
def Small (S : Set ι) : Prop := Regular (project U S) ∧ Regular (sectionSpace U S)

/-- The order budget is inclusive. The restriction to orders at most L
corresponds to a tangle of order L + 1. -/
structure Tangle (L : ℕ) (P : Set ι → Prop) : Prop where
  orient : ∀ S, cutOrder U S ≤ L → (P S ↔ ¬ P Sᶜ)
  avoid : ∀ X Y Z, cutOrder U X ≤ L → cutOrder U Y ≤ L → cutOrder U Z ≤ L →
    P X → P Y → P Z → X ∪ Y ∪ Z ≠ Set.univ
  single : ∀ i, P {i}

/-- Only minors with strictly fewer nonregular layers need a previous bound. -/
def LowerCount (a : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (V : Submodule (ZMod 2) (κ → ZMod 2)),
    Minor U V → nonregularity V < nonregularity U → regularDistance V ≤ a

end GroupOptimization.DeltaModularIP.Shared.Flag

end
