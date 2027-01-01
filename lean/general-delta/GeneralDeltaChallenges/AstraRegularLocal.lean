import GeneralDeltaChallenges.AstraRegularLink
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Pairing over the localization of ℤ at p, Appendix B

A cocycle is specified by its unique row parameter, since all matrices
are transposed relative to the manuscript. -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Link.Local

open Matrix Binary Function

variable {p r : ℕ} [Fact p.Prime] {E : Type}
abbrev den (p : ℕ) [Fact p.Prime] :=
  @Ideal.primeCompl _ _ (RingHom.ker (Int.castRingHom (ZMod p))) (RingHom.ker_isPrime _)

abbrev O (p : ℕ) [Fact p.Prime] := Localization (den p)

def red (p : ℕ) [Fact p.Prime] : O p →+* ZMod p :=
  IsLocalization.lift (g := Int.castRingHom (ZMod p)) (M := den p)
    fun d ↦ isUnit_iff_ne_zero.mpr d.property

def word (A : Matrix (Fin r) E (O p)) (t : Fin r → ZMod p) :=
  t ᵥ* A.map (red p)

def Lift (A : Matrix (Fin r) E (O p)) (V : Submodule (ZMod p) (E → ZMod p)) :=
  Injective (word A) ∧ ∀ y, y ∈ V ↔ ∃ t, word A t = y

def digit (x : E → ZMod p) : E → O p := fun i ↦ (x i).val

open scoped Classical in
def divide (p : ℕ) [Fact p.Prime] (z : O p) : O p :=
  if h : (p : O p) ∣ z then h.choose else 0

variable [Fintype E]

def link (A : Matrix (Fin r) E (O p)) (x : E → ZMod p) (t : Fin r → ZMod p) :=
  red p (divide p (digit t ⬝ᵥ A *ᵥ digit x))

/-- B.A. Express division by p by an exact identity inside the localization. -/
def Representatives : Prop :=
  ∀ {p r : ℕ} [Fact p.Prime] {E : Type} [Fintype E] (A : Matrix (Fin r) E (O p))
    (V : Submodule (ZMod p) (E → ZMod p)), Lift A V →
    ∀ x ∈ dual V, ∀ t u v, red p ∘ u = x → red p ∘ v = t →
      (∀ e, word A t e ≠ 0 → u e = 0) →
      ∃ z, v ⬝ᵥ A *ᵥ u = (p : O p) * z ∧ link A x t = red p z

/-- B.B. Change on the left since the matrices are transposed. -/
def Change : Prop :=
  ∀ {p r : ℕ} [Fact p.Prime] {E : Type} [Fintype E] (A : Matrix (Fin r) E (O p))
    (V : Submodule (ZMod p) (E → ZMod p)), Lift A V →
    ∀ Q : Matrix (Fin r) (Fin r) (O p), IsUnit Q.det →
      Lift (Q*A) V ∧
      (∀ I : Fin r → E, ((Q*A).submatrix id I).det = Q.det * (A.submatrix id I).det) ∧
      (∀ t, word (Q*A) t = word A (t ᵥ* Q.map (red p)) ∧ ∀ x ∈ dual V,
        Apart x (word (Q*A) t) → link (Q*A) x t = link A x (t ᵥ* Q.map (red p)))

/-- B.C. Includes the parameter identity and the domain conditions on the sums. -/
def Rectangle : Prop :=
  ∀ {p r : ℕ} [Fact p.Prime] {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
    (A : Matrix (Fin r) E (O p)) (V : Submodule (ZMod p) (E → ZMod p)), Lift A V →
    ∀ (x : I → E → ZMod p) (t : J → Fin r → ZMod p), (∀ i, x i ∈ dual V) →
      (∀ i j, Apart (x i) (word A (t j))) →
      ∀ (a : I → ZMod p) (b : J → ZMod p),
      let X := ∑ i, a i • x i
      let T := ∑ j, b j • t j
      X ∈ dual V ∧ word A T = ∑ j, b j • word A (t j) ∧ Apart X (word A T) ∧
      link A X T = ∑ i, ∑ j, a i * b j * link A (x i) (t j)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Link.Local
