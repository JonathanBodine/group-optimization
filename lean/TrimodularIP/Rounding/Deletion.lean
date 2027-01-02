import TrimodularIP.Rounding.SignedMultipliers

/-!
# Finite-form position deletion (lem:delete)

Farkas multipliers give a feasible pair in the signed multiplier LP.
Delete exactly the old rows with positive negative-part multipliers
in an integral optimum.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Finset Circuits Sites Representatives
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Deletion

private theorem multipliers (D : Matrix ι κ ℤ) (φ : κ → ℤ) (β : ι → ℝ)
    (h : ∀ x, 0 ≤ realMat D *ᵥ x → 0 ≤ realVec φ ⬝ᵥ x + β ⬝ᵥ (realMat D *ᵥ x)) :
    ∃ a : ι → ℝ, 0 ≤ a ∧ ∀ x, a ⬝ᵥ (realMat D *ᵥ x) =
      realVec φ ⬝ᵥ x + β ⬝ᵥ (realMat D *ᵥ x) := by
  let A := (realMat D).mulVecLin
  let f := row (realVec φ) + (row β).comp A
  obtain ⟨_, a, _, ha, hd, _⟩ := finiteLPDuality (-A) 0 (-f)
    ⟨0, by simp⟩ ⟨0, fun x hx ↦ neg_nonpos.mpr (h x (neg_nonpos.mp hx))⟩
  refine ⟨a, ha, fun x ↦ ?_⟩
  have he : a ⬝ᵥ (-(realMat D *ᵥ x)) = -(realVec φ ⬝ᵥ x + β ⬝ᵥ (realMat D *ᵥ x)) := hd x
  rwa [dotProduct_neg, neg_inj] at he

end Deletion

/-- **Finite-form position deletion** (lem:delete). The matrix may have
a kernel, since neither the identity rows nor pointedness are needed here.
Only the old rows of the test vector are assumed nonnegative. -/
theorem finiteFormPositionDeletion {D : Matrix ι κ ℤ} (htu : D.IsTotallyUnimodular)
    (old : Finset ι) (v : κ → ℝ) (hv : ∀ i ∈ old, 0 ≤ (realMat D *ᵥ v) i)
    (φ : κ → ℤ) (β : ι → ℝ) (hb : ∀ i ∈ old, 0 ≤ β i)
    (h : ∀ x, 0 ≤ realMat D *ᵥ x →
      0 ≤ realVec φ ⬝ᵥ x + ∑ i ∈ old, β i * (realMat D *ᵥ x) i) :
    ∃ S ⊆ old, (∀ x, 0 ≤ realMat D *ᵥ x → (∀ i ∈ S, (realMat D *ᵥ x) i = 0) →
        0 ≤ realVec φ ⬝ᵥ x) ∧
      ∑ i ∈ S, (realMat D *ᵥ v) i ≤ ∑ i ∈ old, β i * (realMat D *ᵥ v) i := by
  let d : ι → ℝ := fun i ↦ if i ∈ old then β i else 0
  have he (y : ι → ℝ) : d ⬝ᵥ y = ∑ i ∈ old, β i * y i := by
    simp [dotProduct, d, ite_mul]
  let Y : old → ℝ := fun i ↦ (realMat D *ᵥ v) i.val
  let B : old → ℝ := fun i ↦ β i.val
  have hB : 0 ≤ B := fun i ↦ hb i.val i.property
  obtain ⟨u, hu, hu'⟩ := Deletion.multipliers D φ d (fun x hx ↦ by rw [he]; exact h x hx)
  have repr (x : κ → ℝ) : u ⬝ᵥ (realMat D *ᵥ x) = realVec φ ⬝ᵥ x +
      B ⬝ᵥ (fun i : old ↦ (realMat D *ᵥ x) i.val) := by
    rw [hu', he, sum_subtype old (p := fun i ↦ i ∈ old) (fun _ ↦ Iff.rfl)]
    rfl
  obtain ⟨a, b, ha, hb', hrepr, hopt⟩ := Deletion.signedMultipliers htu old φ Y
    (fun i ↦ hv i.val i.property) u B hu hB repr
  let T := univ.filter fun i : old ↦ 1 ≤ b i
  let e : old ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨T.map e, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact j.property
  · intro x hx hz
    have hk : realVec b ⬝ᵥ (fun i : old ↦ (realMat D *ᵥ x) i.val) = 0 := by
      refine sum_eq_zero fun i _ ↦ ?_
      by_cases hi : 1 ≤ b i
      · exact mul_eq_zero_of_right _ (hz (e i) (mem_map.mpr
          ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩))
      have hn : 0 ≤ b i := hb' i
      have heq : b i = 0 := by omega
      simp [heq]
    rw [← hrepr, hk, sub_zero]
    exact dotProduct_nonneg_of_nonneg (fun i ↦ by
      change (0 : ℝ) ≤ (a i : ℝ)
      exact_mod_cast ha i) hx
  · rw [sum_map, sum_subtype old (p := fun i ↦ i ∈ old) (fun _ ↦ Iff.rfl)]
    apply le_trans _ (hopt u B hu hB repr)
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun i _ ↦ ?_
    change (if 1 ≤ b i then Y i else 0) ≤ (b i : ℝ) * Y i
    have hy : 0 ≤ Y i := hv i.val i.property
    split
    · exact le_mul_of_one_le_left hy (by exact_mod_cast ‹1 ≤ b i›)
    · exact mul_nonneg (by exact_mod_cast (show 0 ≤ b i from hb' i)) hy

end GroupOptimization.TrimodularIP
