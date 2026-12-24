module

public import TrimodularChallenges.Main
public import GroupOptimization.Circuits.Rational
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Proposition 4.7 (prop:coloring-switch) · Eliminating color-form errors

Keep internal and exterior coordinates on the same index type, padding by
zero. A charge is tested on an integral lift. No character row is supplied.
-/

@[expose] public section
noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Polyhedra IP GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Recoloring

variable {ι : Type} [Fintype ι] {p : ℕ}

def eraseOn (S : Set ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := if i ∈ S then 0 else x i
  map_add' x y := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' t x := by ext i; by_cases h : i ∈ S <;> simp [h]

def restricted (V : Submodule ℝ (ι → ℝ)) (S : Set ι) := V ⊓ LinearMap.ker (eraseOn S)

def exterior (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) := V.map (eraseOn I)

def offSupport (r : ι → ℤ) := Finset.univ.filter fun i ↦ r i = 0

def gainRow (I : Finset ι) (r : ι → ℤ) : ι → ℤ :=
  (fun i ↦ if i ∈ I then 1 else 0) + r

def Charged (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (p : ℕ) (r q : ι → ℤ) : Prop :=
  ∃ v : ι → ℤ, realVec v ∈ V ∧ (fun i ↦ if i ∈ (I : Set ι) then 0 else v i) = q ∧
    ¬ (p : ℤ) ∣ gainRow I r ⬝ᵥ v

/-- Conditions (C1)–(C4). A component through an active coordinate i
consists of the positions sharing a circuit with i. -/
structure Conditions (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (p : ℕ)
    (r : ι → ℤ) (b : ι → ℝ) (δ β : ℝ) : Prop where
  tu : ∃ k : ℕ, ∃ T : Matrix (Fin k) ι ℤ, T.IsTotallyUnimodular ∧ null T = V
  modulus : p = 2 ∨ p = 3
  external : ∀ i ∈ I, r i = 0
  bound : ∀ q, Circuit V q → |gainRow I r ⬝ᵥ q| ≤ 3
  positive : ∃ x ∈ V, 0 ≤ x ∧ Function.support x = (I : Set ι)
  neutral : ∀ q, realVec q ∈ restricted V I → (p : ℤ) ∣ gainRow I r ⬝ᵥ q
  working : let W := restricted (exterior V I) (offSupport r)
            ∀ i, (∃ x ∈ W, x i ≠ 0) →
              ∃ q, realVec q ∈ restricted W {j | ∃ u, Circuit W u ∧ u i ≠ 0 ∧ u j ≠ 0} ∧
                Charged V I p r q
  nonneg : 0 ≤ b
  pays : ∀ q, Circuit (restricted (exterior V I) (offSupport r)) q → 0 ≤ q →
    Charged V I p r q → β ≤ b ⬝ᵥ realVec q
  pos : 0 < δ
  gap : δ * 216 ≤ β

def Valid (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (c : ι → Fin p) : Prop :=
  ∀ q, Circuit (restricted V I) q → 0 ≤ q → ∀ a, ∑ i ∈ I.filter (fun j ↦ c j = a), q i = 1

/-- The integral exterior rows agree with the color forms on all real lifts. -/
def Forms (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (r : ι → ℤ)
    (c : ι → Fin p) (G : Fin p → ι → ℤ) : Prop :=
  ∀ a, (∀ i ∈ I, G a i = 0) ∧ ∀ x ∈ V, realVec (G a) ⬝ᵥ x =
    realVec (gainRow I r - (p : ℤ) • (fun i ↦
      if i ∈ I.filter (fun j ↦ c j = a) then (1 : ℤ) else 0)) ⬝ᵥ x

/-- Simultaneously swap two colors on selected components of their
positive-circuit graph. The assignment outside I is immaterial. -/
def Switch (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (c d : ι → Fin p) : Prop :=
  Valid V I c ∧ Valid V I d ∧
  ∃ (a b : Fin p) (L : ι → ι) (σ : ι → ℤ), a ≠ b ∧
    (∀ i j, L i = L j ↔ Relation.EqvGen (fun u v ↦
      u ∈ I.filter (fun t ↦ c t = a) ∧ v ∈ I.filter (fun t ↦ c t = b) ∧
      ∃ q, Circuit (restricted V I) q ∧ 0 ≤ q ∧ q u = 1 ∧ q v = 1) i j) ∧
    (∀ i, σ i = 1 ∨ σ i = -1) ∧
    d = fun i ↦ (if σ (L i) = -1 then Equiv.swap a b else Equiv.refl _) (c i)

inductive Path (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) :
    ℕ → (ι → Fin p) → (ι → Fin p) → Prop
  | refl (c) : Path V I 0 c c
  | step {k c d e} : Switch V I c d → Path V I k d e → Path V I (k+1) c e

end Recoloring

open Recoloring

/-- Part (a) uses real prices. For (b) rational columns span V, the price,
threshold and box are rational, and β and the TU witness are promises.
One program works for any designated color d (in particular the last).
The arithmetic bound uses m+n, with the input width included in the bit
bound. The switch count is a path bound from a fixed initial assignment
independent of the price, box, threshold and requested color. -/
def ColorFormErrors : Prop :=
  (∀ {ι : Type} [Fintype ι] (V : Submodule ℝ (ι → ℝ)) (I : Finset ι)
      (p : ℕ) (b : ι → ℝ) (δ β : ℝ), Conditions V I p 0 b δ β →
    ∃ c : ι → Fin p, ∃ G, Valid V I c ∧ Forms V I 0 c G ∧
      ∀ q, Circuit (exterior V I) q → 0 ≤ q → b ⬝ᵥ realVec q < δ → ∀ a, G a ⬝ᵥ q = 0) ∧
  ∃ (program : ICode) (s t : ℕ)
    (start : ∀ {m n p : ℕ}, Mat ℚ n m → Finset (Fin n) → Vec ℤ n → 0 < p → Fin n → Fin p),
    ∀ {m n p : ℕ} (B : Fin n → Fractions m) (I : Finset (Fin n)) (r : Vec ℤ n)
        (cost box : Fractions n) (threshold : Fractions 1) (β : ℝ) (d : Fin p),
      let A := Matrix.of fun i ↦ (B i).val
      let V := LinearMap.range (A.map (Rat.castHom ℝ)).mulVecLin
      let U := exterior V I
      let S := offSupport r
      let b := fun i ↦ (cost.val i : ℝ)
      let x := fun i ↦ (box.val i : ℝ)
      let δ := (threshold.val 0 : ℝ)
      let input := Value.pair (.fractions threshold) (.pair (.idx m) (.pair (.idx p) (.pair (.idx d.val)
        (.pair (.vec n (fun i ↦ .fractions (B i))) (.pair (.mask I) (.pair (.mask S)
          (.pair (.integerVector r) (.pair (.fractions cost) (.fractions box)))))))))
      Conditions V I p r b δ β → x ∈ U → 0 ≤ x →
      Runs program s t (m+n) input (fun out ↦
        let c₀ := start A I r (Nat.zero_lt_of_lt d.isLt)
        ∃ (c : Fin n → Fin p) (G : Fin p → Vec ℤ n),
          out = .pair (.vec n fun i ↦ .idx (c i).val) (.integerVector (G d)) ∧
          Valid V I c₀ ∧ Valid V I c ∧ Forms V I r c G ∧
          (∃ k ≤ Module.finrank ℝ (restricted U S), Path V I k c₀ c) ∧
          ∀ z ∈ U, -x ≤ z → z ≤ x → realVec (G d) ⬝ᵥ z ≤
            3 * (∑ i ∈ (Sᶜ : Finset (Fin n)), x i) + 3 / δ * (b ⬝ᵥ x))

end GroupOptimization.TrimodularIP
