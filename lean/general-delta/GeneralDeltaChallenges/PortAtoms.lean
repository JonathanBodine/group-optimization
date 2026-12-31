import GeneralDeltaChallenges.Regularity

/-! # Circuits detected by a proper subspace -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

/-- A nonzero rational dependency, considered up to scaling. -/
def atom (K : Submodule ℚ (ι → ℚ)) (x : ι → ℚ) : Prop :=
  x ∈ K ∧ x ≠ 0 ∧ ∀ y ∈ K, support y ⊆ support x → ∃ a : ℚ, y = a • x

/-- No nontrivial partition splits the dependency space. -/
def linked (K : Submodule ℚ (ι → ℚ)) : Prop :=
  ∀ X : Set ι, (∀ z ∈ K, X.indicator z ∈ K) → X = ∅ ∨ X = Set.univ

def Detection : Prop :=
  ∀ {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)}, linked K → H < K →
    (∀ x, atom K x → x ∉ H → x ∈ R) → K ≤ R

/-- Unit magnitude on each primitive circuit, stated without choosing its sign. -/
def uniform (K : Submodule ℚ (ι → ℚ)) : Prop :=
  ∀ x, atom K x → ∀ i j, x i ≠ 0 → x j ≠ 0 → |x i| = |x j|

abbrev Form (ι : Type) := (ι → ℚ) →ₗ[ℚ] ℚ

def channel (K : Submodule ℚ (ι → ℚ)) (f : Form ι) : Prop :=
  ∀ x, atom K x → ∀ i, x i ≠ 0 → f x = 0 ∨ |f x| = |x i|

def triangle (K : Submodule ℚ (ι → ℚ)) (f g : Form ι) : Prop :=
  channel K f ∧ channel K g ∧ channel K (f-g)

def inactive (K : Submodule ℚ (ι → ℚ)) (X : Set ι) : Submodule ℚ (ι → ℚ) where
  carrier := {x | x ∈ K ∧ X.indicator x ∈ K}
  add_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    exact ⟨K.add_mem hx hy,by rw [Set.indicator_add']; exact K.add_mem px py⟩
  zero_mem' := ⟨K.zero_mem, by simp⟩
  smul_mem' := by
    rintro a x ⟨hx,px⟩
    exact ⟨K.smul_mem a hx,by convert K.smul_mem a px using 1; ext j; by_cases h : j ∈ X <;> simp [h]⟩

def Splice : Prop :=
  ∀ {ι : Type} [Fintype ι] {K : Submodule ℚ (ι → ℚ)} {X : Set ι},
    finrank ℚ K = finrank ℚ (inactive K X) + 1 →
    ∀ x y, atom K x → atom K y → x ∉ inactive K X → x - y ∈ inactive K X →
      atom K (X.indicator x + Xᶜ.indicator y)

end GroupOptimization.GeneralDeltaIP.PortSign
