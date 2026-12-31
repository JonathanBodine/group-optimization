import GeneralDeltaChallenges.Coupled
import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Data

/-!
# A TU extension with identifiable coordinates from the signed tree

The earlier signed tree distinguishes original and virtual coordinates.
Projection onto the original coordinates need not be injective in the
abstract interface. We can pin redundant coordinates at zero, retaining
all projections and total unimodularity.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain Matrix GroupConstrainedIP

def FaithfulPins : Prop :=
  ∀ {n e N : ℕ} (A : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n),
    ∃ J : Finset (Fin n), (∀ i, π i ∉ J) ∧
      (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 →
        ∃ y : Fin n → ℝ, realMatrix A *ᵥ y = 0 ∧ y ∘ π = x ∘ π ∧ ∀ j ∈ J, y j = 0) ∧
      (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 → x ∘ π = 0 →
        (∀ j ∈ J, x j = 0) → x = 0)

def PinSystem : Prop :=
  ∀ {n e : ℕ} (A : Matrix (Fin e) (Fin n) ℤ), A.IsTotallyUnimodular →
    ∀ J : Finset (Fin n), ∃ (s : ℕ) (E : Matrix (Fin s) (Fin n) ℤ),
      E.IsTotallyUnimodular ∧ LinearIndependent ℚ (overQ E).row ∧
      ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ↔ realMatrix A *ᵥ x = 0 ∧ ∀ i ∈ J, x i = 0

/-- Paper II, Lemma 5.3, with all real and virtual coordinates retained. -/
def JointSystem : Prop :=
  ∀ {N b k n : ℕ} (S : SignedTree N b k), S.Valid → ∀ ρ : Coordinates N k ≃ Fin n,
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin n) ℤ), A.IsTotallyUnimodular ∧
      (∀ x : Fin n → ℤ, A *ᵥ x = 0 ↔ Joint S univ (x ∘ ρ)) ∧
      (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 ↔ Joint S univ (x ∘ ρ))

variable {N h b k n e : ℕ}

structure SignedModel (T : Matrix (Fin h) (Fin N) ℤ) (S : SignedTree N b k) : Prop where
  valid : S.Valid
  integer : ∀ x : Fin N → ℤ, T *ᵥ x = 0 ↔ S.Matched x
  real : ∀ x : Fin N → ℝ, realMatrix T *ᵥ x = 0 ↔ S.Matched x

def SignedModels : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), 0 < N → T.IsTotallyUnimodular →
    ∃ (b k : ℕ) (S : SignedTree N b k), SignedModel T S

/-- The trace coordinates and the zero constraints on them are retained
in their original names. -/
structure TreeExtension (T : Matrix (Fin h) (Fin N) ℤ) (S : SignedTree N b k)
    (E : Matrix (Fin e) (Fin n) ℤ) (ρ : Coordinates N k ≃ Fin n)
    (J : Finset (Coordinates N k)) : Prop where
  coupled : Coupled T E (ρ ∘ Sum.inl)
  auxiliary : ∀ i : Fin N, Sum.inl i ∉ J
  int : ∀ x : Fin n → ℤ, E *ᵥ x = 0 ↔ Joint S univ (x ∘ ρ) ∧ ∀ i ∈ J, x (ρ i) = 0
  real : ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ↔ Joint S univ (x ∘ ρ) ∧ ∀ i ∈ J, x (ρ i) = 0

def SignedExtension : Prop :=
  ∀ {N h b k : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (S : SignedTree N b k), SignedModel T S →
    ∃ (n e : ℕ) (E : Matrix (Fin e) (Fin n) ℤ) (ρ : Coordinates N k ≃ Fin n)
      (J : Finset (Coordinates N k)), TreeExtension T S E ρ J

end GroupOptimization.GeneralDeltaIP.Packing
