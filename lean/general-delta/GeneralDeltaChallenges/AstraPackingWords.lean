import GeneralDeltaChallenges.Paper7Packing

/-! # Theorem 17.3. Fractional packings with labels outside a subgroup -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking

open Matrix Finset Gain Paper.S7

variable {N h : ℕ} {G : Type} [AddCommGroup G]

/-- Includes the empty word. -/
def BinaryKernel (T : Matrix (Fin h) (Fin N) ℤ) (x : Fin N → ℤ) : Prop :=
  T *ᵥ x = 0 ∧ ∀ i, x i = 0 ∨ x i = 1

/-- The labels of the columns are the images of the standard basis under γ. -/
def spectrum (T : Matrix (Fin h) (Fin N) ℤ) (γ : (Fin N → ℤ) →+ G) : Set G :=
  γ '' {x | BinaryKernel T x}

def ContainsGroups (S : Set G) (H : AddSubgroup G) : Prop :=
  ∀ K : AddSubgroup G, (K : Set G) ⊆ S → K ≤ H

def WordBound : Prop :=
  ∀ q : ℕ, ∃ b : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), T.IsTotallyUnimodular →
    ∀ (γ : (Fin N → ℤ) →+ G) (H : AddSubgroup G),
      ContainsGroups (spectrum T γ) H →
      Packed (fun x ↦ BinaryKernel T x ∧ γ x ∉ H) b

def PrimeBound : Prop :=
  ∀ q p : ℕ, p.Prime → ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
    ¬ p ∣ Fintype.card G →
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), T.IsTotallyUnimodular →
    ∀ (γ : (Fin N → ℤ) →+ G) (c : Fin N → ℤ),
      (∀ x, BinaryKernel T x → γ x = 0 → c ⬝ᵥ x = 0) →
      Packed (fun x ↦ Circuit T x ∧ ¬ (p : ℤ) ∣ c ⬝ᵥ x) b

def Words : Prop := WordBound ∧ PrimeBound

end GroupOptimization.GeneralDeltaIP.AstraPacking
