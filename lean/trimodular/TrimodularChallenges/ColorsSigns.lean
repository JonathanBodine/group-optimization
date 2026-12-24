module

public import TrimodularChallenges.Colors

/-! # Lemmas 4.5 and 4.6 · Signs of exchange forms -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM.Machine
open scoped Classical

namespace Recoloring

variable {ι : Type} [Fintype ι]

def componentAt (W : Submodule ℝ (ι → ℝ)) (i : ι) : Set ι :=
  {j | ∃ u, Circuit W u ∧ u i ≠ 0 ∧ u j ≠ 0}

def CheapPair (W : Submodule ℝ (ι → ℝ)) (price : ι → ℝ) (δ : ℝ)
    (F : ι → ι → ℤ) (q : ι → ℤ) : Prop :=
  Circuit W q ∧ 0 ≤ q ∧ price ⬝ᵥ realVec q < δ ∧
    (Finset.univ.filter fun j ↦ F j ⬝ᵥ q ≠ 0).card = 2

end Recoloring
open Recoloring

/-- Lemma 4.5 (lem:cancel). Balance is tested on every supported
lattice vector. The conclusion gives equality of the two products. -/
def BalancedExchangeRatio : Prop :=
  ∀ {ι : Type} [Fintype ι] (V : Submodule ℝ (ι → ℝ)) (I : Finset ι)
      (p : ℕ) (r : ι → ℤ) (c : ι → Fin p) (a b : Fin p) (L : ι → ι) (F : ι → ι → ℤ),
    let U := exterior V I
    let W := restricted U (offSupport r)
    Internal V I p r →
    (∀ i, (∃ x ∈ W, x i ≠ 0) → ∃ v, realVec v ∈ restricted W (componentAt W i) ∧
      Recoloring.Charged V I p r v) →
    Valid V I c → a ≠ b → Components V I c a b L → Exchanges V I c a b L F →
    ∀ i, (∃ x ∈ W, x i ≠ 0) → ∀ B ⊆ componentAt W i,
      (∀ v, realVec v ∈ W → Function.support v ⊆ B → ¬ Recoloring.Charged V I p r v) →
      ∀ j k q t, Circuit U q → Circuit U t → Function.support q ⊆ B → Function.support t ⊆ B →
        F j ⬝ᵥ q ≠ 0 → F k ⬝ᵥ q ≠ 0 → F j ⬝ᵥ t ≠ 0 → F k ⬝ᵥ t ≠ 0 →
        (F j ⬝ᵥ q) * (F k ⬝ᵥ q) = (F j ⬝ᵥ t) * (F k ⬝ᵥ t)

/-- Lemma 4.6 (lem:consistent). One signing works even for the family
of all eligible circuits. The uniform program takes just the supplied
equations, with n ones indicating the variable count for an empty list.
Prices and thresholds may be real because they are promises only. -/
def ConsistentExchangeSigns : Prop :=
  (∀ {ι : Type} [Fintype ι] (V : Submodule ℝ (ι → ℝ)) (I : Finset ι)
      (p : ℕ) (r : ι → ℤ) (price : ι → ℝ) (δ β : ℝ)
      (c : ι → Fin p) (a b : Fin p) (L : ι → ι) (F : ι → ι → ℤ),
    Conditions V I p r price δ β → Valid V I c → a ≠ b →
    Components V I c a b L → Exchanges V I c a b L F →
    ∃ σ : ι → ℤ, (∀ j, σ j = 1 ∨ σ j = -1) ∧
      ∀ q, CheapPair (restricted (exterior V I) (offSupport r)) price δ F q →
        ∑ j, σ j * (F j ⬝ᵥ q) = 0) ∧
  ∃ (program : ICode) (s t : ℕ), ∀ {m n p : ℕ}
      (V : Submodule ℝ (Fin n → ℝ)) (I : Finset (Fin n)) (r : Vec ℤ n)
      (price : Vec ℝ n) (δ β : ℝ) (c : Fin n → Fin p) (a b : Fin p)
      (L : Fin n → Fin n) (F : Fin n → Vec ℤ n),
    Conditions V I p r price δ β → Valid V I c → a ≠ b →
    Components V I c a b L → Exchanges V I c a b L F →
    ∀ Q : Fin m → Vec ℤ n,
      (∀ i, CheapPair (restricted (exterior V I) (offSupport r)) price δ F (Q i)) →
      Runs program s t (m+n)
        (.pair (.integerMatrix ((of Q) * (of F)ᵀ))
          (.fractions (⟨1,1,fun _ ↦ zero_lt_one⟩ : Fractions n)))
        (fun out ↦ ∃ σ : Vec ℤ n, out = .integerVector σ ∧ (∀ j, σ j = 1 ∨ σ j = -1) ∧
          ∀ i, ∑ j, σ j * (F j ⬝ᵥ Q i) = 0)

end GroupOptimization.TrimodularIP
