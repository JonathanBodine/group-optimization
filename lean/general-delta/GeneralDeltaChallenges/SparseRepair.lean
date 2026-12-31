import GeneralDeltaChallenges.Regularity

/-! # Simultaneous repair of sparse binary equations

The terminal charge in c388fcad589b5103 uses width three. Here the width
is arbitrary, and both codimensions are kept separately for the reverse steps.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.GeneralDeltaIP.Binary

/-- Codimension of the intersection in the first space. -/
noncomputable def deficit {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (U R : Submodule K E) : ℕ :=
  finrank K U - finrank K ↥(U ⊓ R)

variable {ι : Type}

/-- An equation has width at most `k` if it vanishes whenever the entries
on some set of at most `k` labels vanish. -/
def SparseEquation (k : ℕ) (f : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∃ S : Finset ι, S.card ≤ k ∧ ∀ x, (∀ a ∈ S, x a = 0) → f x = 0

/-- Force zero entries on `S`, retaining all labels. -/
def pin (R : Submodule (ZMod 2) (ι → ZMod 2)) (S : Finset ι) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  R ⊓ LinearMap.ker (restrictCoords (ZMod 2) (S : Set ι))

/-- One set of pins enforces every equation at a cost controlled by the
width and the comparison deficit, independently of the number of equations. -/
def SparseRepair : Prop :=
  ∀ {ι : Type} [Fintype ι] (U R : Submodule (ZMod 2) (ι → ZMod 2)) (k : ℕ)
    (F : Set ((ι → ZMod 2) →ₗ[ZMod 2] ZMod 2)),
    Regular R → (∀ f ∈ F, SparseEquation k f ∧ U ≤ LinearMap.ker f) →
    ∃ S : Finset ι, S.card ≤ k * deficit R U ∧ Regular (pin R S) ∧ pin R S ≤ R ∧
      (∀ f ∈ F, pin R S ≤ LinearMap.ker f) ∧
      deficit U (pin R S) ≤ deficit U R + k * deficit R U ∧
      deficit (pin R S) U ≤ deficit R U

end GroupOptimization.GeneralDeltaIP.Binary
