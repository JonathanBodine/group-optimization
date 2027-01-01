import GeneralDeltaIP.AstraPacking.Books
import GeneralDeltaChallenges.CornerPacking

/-! # The cographic estimate in cyclic differences of triples of bits -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {V I : Type} [Fintype I]

def CornerRule (T : I → Page G) (c : I → Fin 3 → V) (J : ℕ) (S : Set G) : Prop :=
  ∀ (x : V → ℤ) (a : I → G),
    (∀ i, (T i).Request J (Corner.delta (x ∘ c i)) (a i)) → (∑ i, a i) ∈ S

def CornerBooks : Prop :=
  ∀ q L : ℕ, ∃ b : ℕ, ∀ {G V I : Type} [AddCommGroup G] [Fintype G]
    [Fintype V] [DecidableEq V] [Fintype I], Fintype.card G ≤ q →
    ∀ (S : Set G) (H : AddSubgroup G), ContainsGroups S H →
    ∀ (T : I → Page G) (c : I → Fin 3 → V), CornerRule T c (3*q) S →
    ∀ {R : Type} [Fintype R] (X : R → Finset V) (a : R → I → G) (w : R → ℝ),
      (∀ h i, (T i).allow (Corner.trace (c i) (X h)) (a h i)) →
      (∀ h, (∑ i, a h i) ∉ H) → (∀ h, 0 ≤ w h) →
      (∀ i, (∑ h, if Corner.trace (c i) (X h) ∈ (T i).high then 0 else w h) ≤ (L : ℝ)) →
      (∑ h, w h) ≤ (b : ℝ)

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
