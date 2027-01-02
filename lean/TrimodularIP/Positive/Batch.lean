import TrimodularIP.Positive.Leaf

/-!
# Lemma 10.3, second step. Deleting old zeros after selecting leaves

The surviving entries need not themselves be nonnegative tangent
vectors. We enforce the height bound on the tangent face determined
by their common old zeros.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {O : Set ι} {ℓ : ι → ℝ} {t : (ι → ℝ) →ₗ[ℝ] ℝ} {X : κ → ι}

/-- Retain only old coordinates occurring in the specified list. -/
def kept (O : Set ι) (r : τ → ι → ℝ) (B : Finset τ) : Set ι :=
  {i | i ∈ O → ∃ j ∈ B, r j i ≠ 0}

omit [Fintype ι] in
theorem kept_mono {r : τ → ι → ℝ} {A B : Finset τ} (h : A ⊆ B) :
    kept O r A ⊆ kept O r B := by
  intro i hi ho
  obtain ⟨j,hj,he⟩ := hi ho
  exact ⟨j,h hj,he⟩

theorem Height.batch [Fintype τ] [Nonempty τ] (h : Height V X ℓ t)
    (hsw : ColoringSwitchMarks) (hv : UnitSpace V)
    (hl : Old O ℓ) (ho : ∀ i, X i ∈ O)
    (r : τ → ι → ℝ) (hr : ∀ j, ∀ i ∈ O, r j i = 0 ∨ 1 ≤ r j i)
    (hcheap : ∀ j, ℓ ⬝ᵥ r j ≤ Negative.epsilon)
    (f : τ → κ) (hf : ∀ j i, r j (X i) = if i = f j then 1 else 0) :
    ∃ B : Finset τ, 0 < B.card ∧
      Batching.batchSize (1 / 288) (Fintype.card τ) ≤ B.card ∧
      ∀ x ∈ inside V (kept O r B), 0 ≤ x → leaves X ⬝ᵥ x ≤ t x := by
  obtain ⟨A,J,hA,hJ,hsize,hprice⟩ := h.select hsw hv hl.1 f
  let W := inside V (allowed X (J : Set κ))
  have hform : LatticeForm W (t - row (leaves X)) :=
    (h.integral.restrict _).sub (leaves_form W X)
  have hp (x) (hx : x ∈ W) (hn : 0 ≤ x) :
      -(1-1/5) * (leaves X ⬝ᵥ x) ≤ (t - row (leaves X)) x + 2/eta * (ℓ ⬝ᵥ x) := by
    change _ ≤ (t x - leaves X ⬝ᵥ x) + _
    linarith [hprice x hx hn]
  let w : τ → ℝ := fun j ↦ if j ∈ A then 1 else 0
  have hw : 0 ≤ w := by intro j; simp [w]; split <;> norm_num
  have hsum : ∑ j, w j = (A.card : ℝ) := by simp [w]
  have hcost : ∑ j, w j * (ℓ ⬝ᵥ r j) ≤ (A.card : ℝ) * Negative.epsilon := by
    rw [← hsum,sum_mul]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcheap j) (hw j)
  have hs (j) (_ : 0 < w j) : leaves X ⬝ᵥ r j = 1 := by simp [leaves_eval,hf]
  obtain ⟨S,hS,hvan,hret⟩ := tangent (unit_inside hv _) hform (leaves_old ho) hl
    (by unfold eta; positivity : 0 ≤ 2/eta) (by norm_num : (1:ℝ)/5 ≤ 1) hp hw
    (fun j _ ↦ hr j) hs hcost
  let B := A.filter fun j ↦ survives S (r j)
  have hsum' : ∑ j, (if survives S (r j) then w j else 0) = (B.card : ℝ) := by
    rw [← sum_filter]
    simp [w,B]
    congr 1
    ext j
    simp [and_comm]
  rw [hsum',hsum] at hret
  unfold Negative.epsilon eta at hret
  have hpos : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  refine ⟨B,by exact_mod_cast (show (0:ℝ) < B.card by linarith),
    by unfold Batching.batchSize; linarith,?_⟩
  intro x hx hn
  obtain ⟨hm,hsub⟩ := mem_inside.mp hx
  have hw' : x ∈ W := by
    refine mem_inside.mpr ⟨hm,fun i hi k hki ↦ ?_⟩
    subst i
    obtain ⟨j,hj,he⟩ := hsub hi (ho k)
    have hkj : k = f j := by by_contra hne; simp [hf,hne] at he
    rw [hkj,hJ]
    exact mem_image_of_mem f (mem_filter.mp hj).1
  apply sub_nonneg.mp
  apply hvan x hw' hn
  intro i hi
  by_contra he
  obtain ⟨j,hj,hne⟩ := hsub he (hS hi)
  exact hne ((mem_filter.mp hj).2 i hi)

end GroupOptimization.TrimodularIP.Positive
