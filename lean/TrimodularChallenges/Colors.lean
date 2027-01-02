module

public import TrimodularChallenges.Recoloring

/-! # Lemma 4.3 (lem:color-exist) · Color and exchange forms -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP
open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM.Machine
open scoped Classical

namespace Recoloring

variable {ι : Type} [Fintype ι] {p : ℕ}

/-- The standing setup with only (C1) and (C2). -/
structure Internal (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (p : ℕ) (r : ι → ℤ) : Prop where
  tu : ∃ (ρ : Type) (_ : Fintype ρ) (T : Matrix ρ ι ℤ), T.IsTotallyUnimodular ∧ null T = V
  modulus : p = 2 ∨ p = 3
  external : ∀ i ∈ I, r i = 0
  bound : ∀ q, Circuit V q → |gainRow I r ⬝ᵥ q| ≤ 3
  positive : ∃ x ∈ V, 0 ≤ x ∧ Function.support x = (I : Set ι)
  neutral : ∀ q, realVec q ∈ restricted V I → (p : ℤ) ∣ gainRow I r ⬝ᵥ q

def color (I : Finset ι) (r : ι → ℤ) (c : ι → Fin p) (a : Fin p) :=
  gainRow I r - (p : ℤ) • (fun i ↦ if i ∈ I.filter (fun j ↦ c j = a) then (1 : ℤ) else 0)

/-- L gives equal labels precisely on the connected components. Labels
outside the paired color classes contribute zero exchange forms. -/
def Components (V : Submodule ℝ (ι → ℝ)) (I : Finset ι)
    (c : ι → Fin p) (a b : Fin p) (L : ι → ι) : Prop :=
  ∀ i j, L i = L j ↔ Relation.EqvGen (fun u v ↦
    u ∈ I.filter (fun t ↦ c t = a) ∧ v ∈ I.filter (fun t ↦ c t = b) ∧
    ∃ q, Circuit (restricted V I) q ∧ 0 ≤ q ∧ q u = 1 ∧ q v = 1) i j

/-- Each exterior row evaluates on lifts as the difference of the two
component sums. -/
def Exchanges (V : Submodule ℝ (ι → ℝ)) (I : Finset ι)
    (c : ι → Fin p) (a b : Fin p) (L : ι → ι) (F : ι → ι → ℤ) : Prop :=
  let paired := I.filter (fun i ↦ c i = a) ∪ I.filter (fun i ↦ c i = b)
  ∀ j, (∀ i ∈ I, F j i = 0) ∧ ∀ x ∈ V, realVec (F j) ⬝ᵥ x =
    realVec (fun i ↦ if i ∈ paired ∧ L i = j then (if c i = a then 1 else -1) else 0) ⬝ᵥ x

def appendForms (F : ι → ι → ℤ) : (ι → ℝ) →ₗ[ℝ] ((ι ⊕ ι) → ℝ) where
  toFun x := Sum.elim x fun j ↦ realVec (F j) ⬝ᵥ x
  map_add' x y := by ext i; cases i with
    | inl => rfl
    | inr => exact dotProduct_add _ _ _
  map_smul' t x := by ext i; cases i with
    | inl => rfl
    | inr => exact dotProduct_smul _ _ _

def ExchangeBounds (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (r : ι → ℤ)
    (c : ι → Fin p) (G : Fin p → ι → ℤ) (a b : Fin p) (L : ι → ι) (F : ι → ι → ℤ) : Prop :=
  let U := exterior V I
  let W := U.map (appendForms F)
  (∀ σ : ι → ℤ, (∀ j, σ j = 1 ∨ σ j = -1) →
    let c' := fun i ↦ (if σ (L i) = -1 then Equiv.swap a b else Equiv.refl _) (c i)
    Valid V I c' ∧ Components V I c' a b L ∧ Exchanges V I c' a b L (fun j ↦ σ j • F j) ∧
      ∀ d, d ≠ a → d ≠ b → color I r c' d = color I r c d) ∧
  (∀ q, realVec q ∈ U → G b ⬝ᵥ q - G a ⬝ᵥ q = (p : ℤ) * ∑ j, F j ⬝ᵥ q) ∧
  (∃ (ρ : Type) (_ : Fintype ρ) (T : Matrix ρ (ι ⊕ ι) ℤ), T.IsTotallyUnimodular ∧ null T = W) ∧
  ∀ q : ι → ℤ, Circuit W (Sum.elim q fun j ↦ F j ⬝ᵥ q) →
    let m := ∑ j, |F j ⬝ᵥ q|
    (p = 2 → |r ⬝ᵥ q| + m ≤ 3) ∧
    (p = 3 → (∀ i, r i ≠ 0 → q i = 0) → ∀ d, d ≠ a → d ≠ b →
      3 * m + |G d ⬝ᵥ q| ≤ 6 ∧ G d ⬝ᵥ q ≡ m [ZMOD 2])

end Recoloring
open Recoloring

/-- The first clause includes existence, arbitrary valid colorings and
all choices of component labels. The program computes a valid coloring
from the TU equations, internal mask and p copies of the fraction 1/1. -/
def ColoringExchangeForms : Prop :=
  (∀ {ι : Type} [Fintype ι] (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (p : ℕ) (r : ι → ℤ),
    Internal V I p r →
    (∃ c : ι → Fin p, Valid V I c) ∧
    ∀ c : ι → Fin p, Valid V I c →
      ∃ G, Forms V I r c G ∧
        (∀ a, ∀ x ∈ restricted V I, realVec (color I r c a) ⬝ᵥ x = 0) ∧
        (∀ a, ∀ v : ι → ℤ, realVec v ∈ V → G a ⬝ᵥ v ≡ gainRow I r ⬝ᵥ v [ZMOD p]) ∧
        (∀ q, realVec q ∈ exterior V I → ∑ a, G a ⬝ᵥ q = (p : ℤ) * (r ⬝ᵥ q)) ∧
        (∀ q, Circuit (exterior V I) q → (∀ a, |G a ⬝ᵥ q| ≤ 3) ∧ |r ⬝ᵥ q| ≤ 3) ∧
        ∀ a b, a ≠ b → (∃ L, Components V I c a b L) ∧
          ∀ L, Components V I c a b L → ∃ F, Exchanges V I c a b L F ∧
            ExchangeBounds V I r c G a b L F) ∧
  ∃ (program : ICode) (s t : ℕ), ∀ {m n : ℕ} (T : Mat ℤ m n) (I : Finset (Fin n))
    (p : ℕ) (r : Vec ℤ n), Internal (null T) I p r →
    Runs program s t (m+n) (.pair (.integerMatrix T)
      (.pair (.mask I) (.fractions (⟨1,1,fun _ ↦ zero_lt_one⟩ : Fractions p))))
      (fun out ↦ ∃ c : Fin n → Fin p, out = .vec n (fun j ↦ .idx (c j).val) ∧ Valid (null T) I c)

end GroupOptimization.TrimodularIP
