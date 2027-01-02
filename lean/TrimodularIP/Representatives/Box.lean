import TrimodularIP.Representatives.Duality
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Symmetric boxes and signed support decompositions (§4)

All variables are over the field of the instance. This includes real data
for existence statements and rational data for the LP subroutines.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset

variable {K ι : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]

/-- Weighted ℓ¹ cost of a coordinate row. -/
def cost (a x : ι → K) : K := ∑ i, |a i| * x i

/-- Evaluating a row is linear on the ambient vector space. -/
def row (w : ι → K) : (ι → K) →ₗ[K] K where
  toFun z := w ⬝ᵥ z
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem le_cost (a : ι → K) {x z : ι → K} (hl : -x ≤ z) (hu : z ≤ x) :
    a ⬝ᵥ z ≤ cost a x := by
  refine sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl i, hu i⟩) (abs_nonneg _)

private def boxMap (V : Submodule K (ι → K)) : V →ₗ[K] (ι ⊕ ι → K) :=
  LinearMap.pi fun j ↦ j.elim
    (fun i ↦ (LinearMap.proj i).comp V.subtype)
    (fun i ↦ -((LinearMap.proj i).comp V.subtype))

/-- Equation (box-dual). There is simultaneous attainment. The optimal
evaluations on the box and on all representing rows coincide. -/
theorem boxDuality (V : Submodule K (ι → K)) (h x : ι → K) (hx : 0 ≤ x) :
    ∃ (z a : ι → K), z ∈ V ∧ -x ≤ z ∧ z ≤ x ∧
      (∀ v ∈ V, a ⬝ᵥ v = h ⬝ᵥ v) ∧ cost a x = h ⬝ᵥ z ∧
      (∀ v ∈ V, -x ≤ v → v ≤ x → h ⬝ᵥ v ≤ h ⬝ᵥ z) ∧
      (∀ r, (∀ v ∈ V, r ⬝ᵥ v = h ⬝ᵥ v) → cost a x ≤ cost r x) := by
  let b := Sum.elim x x
  have ok (v : V) : boxMap V v ≤ b ↔ -x ≤ v.val ∧ v.val ≤ x := by
    constructor
    · intro h
      exact ⟨fun i ↦ neg_le.mp (h (.inr i)), fun i ↦ h (.inl i)⟩
    · rintro ⟨l, u⟩ (i | i)
      · exact u i
      · exact neg_le.mp (l i)
  have h0 : boxMap V 0 ≤ b := (ok _).mpr ⟨fun i ↦ neg_nonpos.mpr (hx i), hx⟩
  obtain ⟨z, y, hz, hy, hd, hopt, _⟩ := finiteLPDuality (boxMap V) b
    ((row h).comp V.subtype) ⟨0, h0⟩
    ⟨cost h x, fun v hv ↦ le_cost h ((ok v).mp hv).1 ((ok v).mp hv).2⟩
  let u : ι → K := fun i ↦ y (.inl i)
  let l : ι → K := fun i ↦ y (.inr i)
  let a := u - l
  have ha (v : ι → K) (hv : v ∈ V) : a ⬝ᵥ v = h ⬝ᵥ v := by
    have H := hd ⟨v, hv⟩
    rw [dotProduct, Fintype.sum_sum_type] at H
    change u ⬝ᵥ v + l ⬝ᵥ (-v) = h ⬝ᵥ v at H
    rwa [sub_dotProduct, sub_eq_add_neg, ← dotProduct_neg]
  have hcost : cost a x ≤ h ⬝ᵥ z.val := by
    change h ⬝ᵥ z.val = y ⬝ᵥ b at hopt
    rw [hopt, dotProduct, Fintype.sum_sum_type, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    change |u i - l i| * x i ≤ u i * x i + l i * x i
    rw [← add_mul]
    have hu : 0 ≤ u i := hy (.inl i)
    have hl : 0 ≤ l i := hy (.inr i)
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (hx i)
  obtain ⟨zl, zu⟩ := (ok z).mp hz
  have he : cost a x = h ⬝ᵥ z.val := hcost.antisymm (by
    rw [← ha _ z.property]
    exact le_cost a zl zu)
  refine ⟨z, a, z.property, zl, zu, ha, he, ?_, ?_⟩
  · intro v hv hl hu
    rw [← he, ← ha v hv]
    exact le_cost a hl hu
  · intro r hr
    rw [he, ← hr _ z.property]
    exact le_cost r zl zu

end GroupOptimization.TrimodularIP.Representatives
