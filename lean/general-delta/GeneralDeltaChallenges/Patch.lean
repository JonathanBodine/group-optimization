import GeneralDeltaChallenges.Waterfill
import GeneralDeltaChallenges.LayerCake
import GeneralDeltaChallenges.SheetPins

/-!
# Two uses of a padded cover of signed literals

Each sheet consists of mutually consistent literals. Excluded literals
have an arc to ground. A test set may use a single sheet, but must be
closed under outgoing arcs of the entire graph.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

structure Patch (V : Type) (l : ℕ) where
  arc : V → V → Prop
  blocked : V → Prop
  sheet : Fin (l+1) → Finset V
  score : V → Fin (l+1) → ℝ

namespace Patch

variable {V : Type} {l : ℕ} (D : Patch V l)

def Test (i : Fin (l+1)) (X : Finset V) : Prop :=
  X ⊆ D.sheet i ∧ (∀ v ∈ X, ¬ D.blocked v) ∧
    ∀ v ∈ X, ∀ w, D.arc v w → w ∈ X

def Good (δ H : ℝ) : Prop :=
  0 < δ ∧ 0 < H ∧ (∀ v, ∃ i, H ≤ D.score v i) ∧
  (∀ v i, 0 < D.score v i → v ∈ D.sheet i) ∧
  ∃ t : ℝ, 0 ≤ t ∧ 4 * t ≤ δ ∧ 2 * (l+1 : ℝ) * t < δ ∧
    ∀ v w, D.arc v w → ∀ i, |D.score v i - D.score w i| ≤ t

def Positive (h : V → ℝ) : Prop :=
  ∀ v, 0 < h v → ¬ D.blocked v ∧ ∀ w, D.arc v w → 0 < h w

def Rising (h : V → ℝ) (δ H : ℝ) : Prop :=
  (∀ v, 0 ≤ h v ∧ h v ≤ H) ∧
  ∀ v, 0 < h v → ¬ D.blocked v ∧ ∀ w, D.arc v w → h v + δ ≤ h w

def Reference (δ H : ℝ) : Prop :=
  ∃ y : V → ℝ, (∀ v, |y v| ≤ H) ∧ ∀ v w, D.arc v w → y v + δ ≤ y w

end Patch

def PatchSupport : Prop :=
  ∀ {V : Type} [Fintype V] {l : ℕ} (D : Patch V l) (δ H : ℝ), D.Good δ H →
    ∀ (h : V → ℝ), D.Rising h δ H → ∀ c : V → ℝ,
      ∃ (i : Fin (l+1)) (X : Finset V), D.Test i X ∧
        ∑ v, c v * h v ≤ ((l+1 : ℝ) * H) * ∑ v ∈ X, c v

def PatchPins : Prop :=
  ∀ l q : ℕ, ∃ k : ℕ, ∀ {G V : Type} [AddCommGroup G] [Fintype G] [Fintype V],
    Fintype.card G ≤ q → ∀ (D : Patch V l) (δ H : ℝ), D.Good δ H → D.Reference δ H →
    ∀ (g : V → G) (c : V → ℤ),
      (∀ i X, D.Test i X → ∑ v ∈ X, g v = 0 → ∑ v ∈ X, c v = 0) →
      ∃ P : Finset V, P.card ≤ k ∧ ∀ h : V → ℝ, D.Positive h →
        (∀ v ∈ P, h v = 0) → ∀ v, 0 < h v → c v = 0

end GroupOptimization.GeneralDeltaIP.Gain
