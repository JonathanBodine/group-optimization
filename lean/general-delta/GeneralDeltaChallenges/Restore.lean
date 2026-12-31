import GeneralDeltaChallenges.SparseRepair
import GeneralDeltaChallenges.Glue

/-!
# Restoring regular comparisons through nested binary gluings

The terminal space is expanded by adding regular pieces, optionally
matching one marker or an ordered triangle of markers. Arbitrary
coordinate readings allow deletion, relabelling and parallel copies,
including subsequent use of a surviving marker. The estimates do not
depend on the number of operations.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Replication

variable {ι : Type}

/-- Every short linear equation valid on U also holds on the comparison R. -/
def Covers (k : ℕ) (U R : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  ∀ f, SparseEquation k f → U ≤ LinearMap.ker f → R ≤ LinearMap.ker f

/-- Binary operations for the reverse steps of c388fcad589b5103.
The actual triangle on the current space can have smaller rank. -/
inductive Expansion (C : Submodule (ZMod 2) (ι → ZMod 2)) :
    {κ : Type} → Submodule (ZMod 2) (κ → ZMod 2) → Prop where
  | refl : Expansion C C
  | read {κ η : Type} [Finite κ] {U : Submodule (ZMod 2) (κ → ZMod 2)}
      (h : Expansion C U) (f : η → κ) : Expansion C (copies U f)
  | independent {κ η : Type} [Finite κ] [Finite η] {U : Submodule (ZMod 2) (κ → ZMod 2)}
      (h : Expansion C U) {P : Submodule (ZMod 2) (η → ZMod 2)} (hp : Regular P) :
      Expansion C (directSum P U)
  | edge {κ η : Type} [Finite κ] [Finite η] {U : Submodule (ZMod 2) (κ → ZMod 2)}
      (h : Expansion C U) {P : Submodule (ZMod 2) (η → ZMod 2)} (hp : Regular P)
      {i : η} (hi : Nonloop P i) (j : κ) :
      Expansion C (matching P U (fun _ : Unit ↦ i) (fun _ ↦ j))
  | triangle {κ η : Type} [Finite κ] [Finite η] {U : Submodule (ZMod 2) (κ → ZMod 2)}
      (h : Expansion C U) {P : Submodule (ZMod 2) (η → ZMod 2)} (hp : Regular P)
      {a : Fin 3 → η} (ha : Triangle P a) {b : Fin 3 → κ}
      (hb : ∀ y ∈ U, y (b 2) = y (b 0) + y (b 1)) :
      Expansion C (matching P U a b)

/-- A single terminal repair suffices for an entire finite sequence. -/
def NestedRestoration : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (U : Submodule (ZMod 2) (κ → ZMod 2)),
    Expansion C U →
    (∀ R, Regular R → ∃ T, Regular T ∧
      deficit U T ≤ deficit C R + 3 * deficit R C ∧ deficit T U ≤ deficit R C) ∧
    regularDistance U ≤ 4 * regularDistance C

end GroupOptimization.GeneralDeltaIP.Binary
