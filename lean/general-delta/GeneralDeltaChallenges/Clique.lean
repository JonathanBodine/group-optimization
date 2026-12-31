import GeneralDeltaChallenges.Models
import GeneralDeltaChallenges.Pair

/-!
# Separating the large-clique and excluded-clique arguments

The no-device case of the pair-join bound and the clique cell theorem
can be replaced independently. The third input is just the first
distance conclusion of f35400e2dce7f4c1.
-/

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap Saturation Triangular

namespace Pair

/-- The special case of 0ff30f94239354cf(3) without devices. -/
def JoinBound : Prop :=
  ∀ (k b : ℕ) (g : ℕ → ℕ), Monotone g → (∀ w, 0 < g w) → ∃ a : ℕ,
    ∀ {ι : Type} [Fintype ι] (U J : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι),
      tau U ≤ k → Minimum.Controlled U g → distance U J ≤ b → Join J S →
      g (2+2*b) < Nat.card S → g (2+2*b) < Nat.card ↥(Sᶜ : Set ι) →
      regularDistance U ≤ a

/-- A cell description of the dual of a small-codimension subspace.
The marks need only be numerous and distributed over the cells. -/
def Model {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (b l n : ℕ) : Prop :=
  ∃ (C V : Type) (_ : Fintype C) (_ : Fintype V) (tag : ι → C)
      (A W : Submodule (ZMod 2) (ι → ZMod 2))
      (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (Q : Set ι),
    W ≤ U ∧ distance U W ≤ b ∧ dual W = A ⊓ LinearMap.ker f ∧ Cells A tag f ∧
      Marked tag Q l ∧ n ≤ Nat.card Q

end Pair

namespace Clique

/-- One coordinate for every unordered pair of distinct vertices. -/
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def difference (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Edge n → ZMod 2) where
  toFun x e := x e.val.1 - x e.val.2
  map_add' _ _ := by funext e; simp; abel
  map_smul' _ _ := by funext e; simp [mul_sub]

def gradient (n : ℕ) := LinearMap.range (difference n)

/-- The part of b6a695effce9cf85(1) used by the distance proof. The
parameter b can be enlarged, and the mark bound need only be constant.
The clique on n+1 vertices supplies at least n distinct marked labels. -/
def Covers : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ b l N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L ≤ D →
      HasMinor (modTwo L) (gradient (n+1)) → Pair.Model (modTwo L) b l n

/-- The distance conclusion for spaces excluding a large clique in both
polarities. This does not ask for the additional common partition. -/
def Excluded : Prop :=
  ∀ (D p : ℕ) (g : ℕ → ℕ), 2 ≤ D → 5 ≤ p → Monotone g → (∀ w, 0 < g w) →
    ∃ a : ℕ, ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L ≤ D →
      Minimum.Controlled (modTwo L) g → ¬ HasMinor (modTwo L) (gradient p) →
      ¬ HasMinor (dual (modTwo L)) (gradient p) → d₂ L ≤ a

/-- The complementary case only requires a sufficiently large clique. -/
def Present : Prop :=
  ∀ (D : ℕ) (g : ℕ → ℕ), 2 ≤ D → Monotone g → (∀ w, 0 < g w) →
    ∃ p a : ℕ, 5 ≤ p ∧
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L ≤ D →
      Minimum.Controlled (modTwo L) g → HasMinor (modTwo L) (gradient p) → d₂ L ≤ a

def LargeCase : Prop := Covers → Pair.JoinBound → Present

def Cases : Prop := BoundedDistance ↔ Present ∧ Excluded

def Reduction : Prop := Covers → Pair.JoinBound → Excluded → BoundedDistance

end Clique

end GroupOptimization.GeneralDeltaIP
