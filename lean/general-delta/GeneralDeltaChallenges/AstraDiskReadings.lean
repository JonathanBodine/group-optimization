import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Attached readings over an arbitrary field (D.3) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk
open Matrix

variable {K H E F : Type} [Field K] [Fintype H] [Fintype E] [Fintype F]
  {G : Matrix E H K} {T : Submodule K (F → K)} {P : T →ₗ[K] (H → K)}


/-- The proof uses only the kernel characterization of connectedness of an
incidence matrix. Thus it applies also to more general gradient operators. -/
def Constants (G : Matrix E H K) := ∀ a, G *ᵥ a = 0 → ∃ c, ∀ i, a i = c

def Attached (G : Matrix E H K) (P : T →ₗ[K] (H → K)) (x : E → K) (w : F → K) :=
  ∃ a, G *ᵥ a = x ∧ ∀ z : T, w ⬝ᵥ z.val = a ⬝ᵥ P z

def Orthogonal (G : Matrix E H K) (P : T →ₗ[K] (H → K)) (x : E → K) (y : F → K) :=
  ∀ u w, Attached G P u w → x ⬝ᵥ u + w ⬝ᵥ y = 0

/-- Restrictions are represented by zero extension. -/
def Pins (G : Matrix E H K) (P : T →ₗ[K] (H → K)) [DecidableEq F] : Prop :=
  ∀ (B : Set F), Function.Bijective (fun z : T ↦ fun i : B ↦ z.val i.val) →
    ∀ b : B → T, (∀ i j : B, (b i).val j.val = if j.val = i.val then 1 else 0) →
    ∀ x w, Attached G P x (B.indicator w) ↔
      ∃ a, G *ᵥ a = x ∧ ∀ i : B, w i.val = a ⬝ᵥ P (b i)

/-- The projected chart is indexed by the original vectors vanishing on Y.
The first conjunct ensures these indices are unique under restriction. -/
def Drop (G : Matrix E H K) (P : T →ₗ[K] (H → K)) : Prop :=
  ∀ Y : Set F,
    Set.InjOn (fun z : T ↦ Yᶜ.indicator z.val) {z | Y.indicator z.val = 0} ∧
    ∀ x w, (∃ u, Attached G P x u ∧ Yᶜ.indicator u = Yᶜ.indicator w) ↔
      ∃ a, G *ᵥ a = x ∧ ∀ z : T, Y.indicator z.val = 0 →
        Yᶜ.indicator w ⬝ᵥ Yᶜ.indicator z.val = a ⬝ᵥ P z

def OrthogonalChart (G : Matrix E H K) (P : T →ₗ[K] (H → K)) : Prop :=
  (∀ x y, Orthogonal G P x y ↔ ∃ z : T, y = z.val ∧ x ᵥ* G = -P z) ∧
    ∀ y v, (∃ x, Orthogonal G P x y ∧ -(x ᵥ* G) = v) ↔ ∃ z : T, y = z.val ∧ v = P z

def Parts (G : Matrix E H K) (P : T →ₗ[K] (H → K)) : Prop :=
  ∀ {I : Type} [Fintype I] (Q : I → Set F),
    (∀ z : T, ∃ b : I → T, (∑ i, b i) = z ∧ ∀ i, (Q i).indicator (b i).val = (b i).val) →
    (∀ a w, Attached G P (G *ᵥ a) w ↔
      ∀ i (z : T), (Q i).indicator z.val = z.val → (Q i).indicator w ⬝ᵥ z.val = a ⬝ᵥ P z) ∧
    ∀ a i, ∃ w, ∀ z : T, (Q i).indicator z.val = z.val →
      (Q i).indicator w ⬝ᵥ z.val = a ⬝ᵥ P z

def AttachedReadings : Prop :=
  ∀ {K H E F : Type} [Field K] [Fintype H] [Fintype E] [Fintype F] [DecidableEq F]
    (G : Matrix E H K) (T : Submodule K (F → K)) (P : T →ₗ[K] (H → K)),
    Constants G → (∀ z, ∑ i, P z i = 0) →
    Pins G P ∧ Drop G P ∧ OrthogonalChart G P ∧ Parts G P

end GroupOptimization.GeneralDeltaIP.Astra.Disk
