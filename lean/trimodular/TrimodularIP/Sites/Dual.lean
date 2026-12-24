import TrimodularIP.Sites.Matrix

/-!
# Integral representatives in the dual

For Lemma 5.3 and Appendix A we use a translated version of box rounding:
only the difference between two coordinate representations has to belong to
the orthogonal complement. The translation is itself integral.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Finset Matrix

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

/-- Coordinatewise rounding of a row, preserving the represented functional
on the subspace and weakly increasing the specified linear objective. -/
theorem round_row (ht : UnitSpace (orth V)) {b : ι → ℤ} {y : ι → ℝ}
    (hy : ∀ w ∈ V, y ⬝ᵥ w = realVec b ⬝ᵥ w)
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ a : ι → ℤ, (∀ w ∈ V, realVec a ⬝ᵥ w = realVec b ⬝ᵥ w) ∧
      (∀ i, ⌊y i⌋ ≤ a i ∧ a i ≤ ⌈y i⌉) ∧ f y ≤ f (realVec a) := by
  have ho : y - realVec b ∈ orth V := by
    intro w hw
    rw [sub_dotProduct, hy w hw, sub_self]
  obtain ⟨z, hz, hr, hf⟩ := ht.round ho f
  have hb : realVec (z + b) = realVec z + realVec b := by ext; simp
  refine ⟨z + b, fun w hw ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [hb, add_dotProduct, hz w hw, zero_add]
  · have h := hr i
    simp only [Pi.sub_apply, realVec_apply, Int.floor_sub_intCast, Int.ceil_sub_intCast] at h
    rw [Pi.add_apply]
    omega
  rw [hb, map_add]
  rwa [map_sub, sub_le_iff_le_add] at hf

/-- Integer Farkas for a TU kernel, the first representation step of
Lemma 5.3. The ambient row b is integral and may have either sign. -/
theorem integral_nonneg_dual (ht : UnitSpace (orth V)) {b : ι → ℤ}
    (hn : ∀ w ∈ V, 0 ≤ w → 0 ≤ realVec b ⬝ᵥ w) :
    ∃ a : ι → ℤ, 0 ≤ a ∧ ∀ w ∈ V, realVec a ⬝ᵥ w = realVec b ⬝ᵥ w := by
  let h : (ι → ℝ) →ₗ[ℝ] ℝ :=
    ⟨⟨fun w ↦ realVec b ⬝ᵥ w, fun x y ↦ dotProduct_add _ x y⟩,
      fun t x ↦ dotProduct_smul t (realVec b) x⟩
  obtain ⟨y, hy, he⟩ := nonneg_dual (V := V) h hn
  obtain ⟨a, ha, hr, _⟩ := round_row ht (b := b) (y := y) he 0
  exact ⟨a, fun i ↦ (Int.floor_nonneg.mpr (hy i)).trans (hr i).1, ha⟩

end GroupOptimization.TrimodularIP.Sites
