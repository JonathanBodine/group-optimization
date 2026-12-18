module

public import GroupOptimization.EP.CharacterCut
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Character coordinates for the open-packing identity

Paper II, Section 7.1. GainGraphs's extra loop variable at v is
1 − yᵥ. This change of variables is an involution. We also identify
characters of the quotient by zero with the original characters.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Wall

open GainGraphs Finset
open scoped Classical

variable {G V E : Type*} [AddCommGroup G] [Fintype G]

theorem card_bottom : Fintype.card (G ⧸ (⊥ : AddSubgroup G)) = Fintype.card G :=
  Fintype.card_congr QuotientAddGroup.quotientBot.toEquiv

def characters (G : Type*) [AddCommGroup G] [Fintype G] :
    Character (⊥ : AddSubgroup G) ≃ AddChar G ℂ :=
  Equiv.ofBijective (fun χ ↦ χ.compAddMonoidHom (QuotientAddGroup.mk' ⊥)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun χ ψ h ↦ AddChar.ext _ _ fun z ↦ ?_,?_⟩
    · obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (⊥ : AddSubgroup G) z
      exact congrArg (fun χ : AddChar G ℂ ↦ χ g) h
    · rw [(characterLaw _).1,card_bottom,AddChar.card_eq])

@[simp] theorem trivial : characters G 1 = 1 := rfl

/-- Original arc and diagonal indeterminates in GainGraphs's coordinates. -/
def symbols (V E : Type*) : E ⊕ V → ArcPoly V E
  | .inl e => MvPolynomial.X (.inl e)
  | .inr v => 1 - MvPolynomial.X (.inr v)

variable [Fintype V] [Fintype E]

/-- Matrix Dχ before passage to the fraction field, with loops
and distinct variables on parallel arcs. -/
def polynomial (D : GainMultidigraph V E G) (χ : AddChar G ℂ) :
    Matrix V V (ArcPoly V E) :=
  Matrix.of fun u v ↦ (if u = v then symbols V E (.inr u) else 0) -
    ∑ e, if D.src e = u ∧ D.dst e = v then
      symbols V E (.inl e) * MvPolynomial.C (χ (D.gain e)) else 0

def matrix (D : GainMultidigraph V E G) (χ : AddChar G ℂ) :
    Matrix V V (ArcField V E) :=
  (polynomial D χ).map (algebraMap (ArcPoly V E) (ArcField V E))

def ports (D : GainMultidigraph V E G) (χ : AddChar G ℂ) (A B : Finset V) :
    Matrix A B (ArcField V E) :=
  ((matrix D χ)⁻¹).submatrix Subtype.val Subtype.val

theorem matrix_eq (D : GainMultidigraph V E G) (χ : Character (⊥ : AddSubgroup G)) :
    matrix D (characters G χ) = fieldMatrix D ⊥ χ := by
  unfold matrix fieldMatrix
  congr 1
  ext u v : 1
  have he (g : G) : charValue ⊥ χ g = characters G χ g := rfl
  by_cases hu : u = v
  · subst v
    simp [polynomial,polynomialMatrix,Fintype.sum_sum_type,withLoops,he,symbols]
    abel
  have hh (x : V) : ¬(x = u ∧ x = v) := fun e ↦ hu (e.1.symm.trans e.2)
  simp [polynomial,polynomialMatrix,Fintype.sum_sum_type,withLoops,he,symbols,hu,hh]
  exact Finset.sum_congr rfl (fun _ _ ↦ by split <;> rename_i h <;> simp [h])

theorem ports_eq (D : GainMultidigraph V E G) (χ : Character (⊥ : AddSubgroup G))
    (A B : Finset V) : ports D (characters G χ) A B = portMatrix D ⊥ χ A B := by
  rw [ports,matrix_eq]
  rfl

theorem invertible (D : GainMultidigraph V E G) (χ : AddChar G ℂ) :
    (matrix D χ).det ≠ 0 := by
  obtain ⟨ψ,rfl⟩ := (characters G).surjective χ
  rw [matrix_eq]
  exact (schurMinors D ⊥ ψ).2.1

end GroupOptimization.Wall
