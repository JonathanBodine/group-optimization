import GeneralDeltaChallenges.Shore

/-! # Pair maps and joins on labelled binary spaces

We keep both local domains on the full label set by zero extension.
This makes the cut, the marked positions and the comparison use the
same labels even when a shore is empty.
-/

namespace GroupOptimization.GeneralDeltaIP.Pair

open Function Binary

variable {ι V C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

def Elementary (x : ι → ZMod 2) : Prop :=
  x ∈ U ∧ x ≠ 0 ∧ ∀ y ∈ U, y ≠ 0 → support y ⊆ support x → support x ⊆ support y

def Mapping [Fintype V] (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) : Prop :=
  (∀ x ∈ U, ∑ v, f x v = 0) ∧
    ∀ x, Elementary U x → Nat.card (support (f x)) ≤ 2

def Supported (S : Set ι) : Prop := ∀ x ∈ U, support x ⊆ S

/-- Agreement of two pair maps on disjoint domains. -/
def Join (S : Set ι) : Prop :=
  ∃ (V : Type) (_ : Fintype V)
    (A B : Submodule (ZMod 2) (ι → ZMod 2))
    (f g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
    Supported A S ∧ Supported B Sᶜ ∧ Mapping A f ∧ Mapping B g ∧
      ∀ z, z ∈ U ↔ ∃ x ∈ A, ∃ y ∈ B, z = x + y ∧ f x = g y

/-- A direct sum of local domains. Selecting whole cells keeps a word in
the domain. The public readings of every single cell use at most three
vertices and have even parity. -/
def Cells [Fintype V] (tag : ι → C) (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) : Prop :=
  (∀ T : Set C, ∀ x ∈ U, (tag ⁻¹' T).indicator x ∈ U) ∧
    (∀ x ∈ U, ∑ v, f x v = 0) ∧
    ∀ c, ∃ W : Set V, Nat.card W ≤ 3 ∧
      ∀ x ∈ U, support x ⊆ tag ⁻¹' {c} → support (f x) ⊆ W

/-- A single common map gives a join on every union of cells. -/
def CellJoins : Prop :=
  ∀ {ι V C : Type} [Fintype ι] [Fintype V] (tag : ι → C)
    (U : Submodule (ZMod 2) (ι → ZMod 2)) (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
    Cells U tag f → Mapping U f ∧
    ∀ T : Set C, Join (U ⊓ LinearMap.ker f) (tag ⁻¹' T)

/-- A cell partition with a uniform upper bound on marked labels in each cell. -/
def Marked (tag : ι → C) (Q : Set ι) (b : ℕ) : Prop :=
  ∀ c, Nat.card ↥(Q ∩ tag ⁻¹' {c}) ≤ b

def Balance : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (tag : ι → C) (Q : Set ι) (b : ℕ),
    Marked tag Q b → 3 * b ≤ Nat.card Q →
    ∃ T : Set C, Nat.card Q ≤ 3 * Nat.card ↥(Q ∩ tag ⁻¹' T) ∧
      Nat.card Q ≤ 3 * Nat.card ↥(Q ∩ (tag ⁻¹' T)ᶜ)

end GroupOptimization.GeneralDeltaIP.Pair
