import TrimodularChallenges.Tangent
import TrimodularIP.Positive.Face

/-! # Corollary 10.2 in the original position coordinates -/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset Filter GroupOptimization.TrimodularIP.Positive Representatives
open scoped Classical

namespace TangentInstance
variable {A : TangentInstance}

theorem Valid.leaf_eval (h : A.Valid) (y : Fin A.n → ℝ) :
    Positive.leaves (leafMap A.κ A.J) ⬝ᵥ T A.D A.F A.v y = A.leafSum y := by
  rw [leaves_eval,leafSum,LinearMap.sum_apply,
    Finset.sum_subtype A.J (p := fun i ↦ i ∈ A.J) (fun i ↦ Iff.rfl)]
  exact sum_congr rfl (fun i _ ↦ T_old (h.leaves _ i.property))

/-- Pull the price back along the inverse on the tight image, apply
rounding on the current face and return only original position indices. -/
theorem Valid.round (h : A.Valid) {C ε : ℝ} (hC : 0 ≤ C) (he : ε ≤ 1)
    {f : (Fin A.n → ℝ) →ₗ[ℝ] ℝ} (hf : A.integral f)
    (hb : ∀ y, A.onFace y → 0 ≤ A.tight y →
      -(1-ε) * A.leafSum y ≤ f y + C * A.oldPrice y) :
    ∃ E : Finset A.ι, A.survives E A.v ∧
      (∀ y, A.onFace y → 0 ≤ A.tight y → A.survives E y → 0 ≤ f y) ∧
      ε * (∑ j, A.w j) - 2*C ≤ A.retained E := by
  obtain ⟨_,c⟩ := chart_exists h.rows ⟨h.feasible,h.vertex⟩ h.fractional
  let M := T A.D A.F A.v
  let W := space A.D A.F A.v A.S
  let O := old A.D A.κ A.v
  let s := Positive.leaves (leafMap A.κ A.J)
  let ℓ := oldLoss A.D A.κ A.v A.ℓ
  let r := fun j ↦ M (realVec (A.r j))
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective M
    (LinearMap.ker_eq_bot.mpr c.injective)
  let g := f.comp R
  have hg (y) : g (M y) = f y := congrArg f (LinearMap.congr_fun hR y)
  have hl : LatticeForm W g := by
    intro q hq
    obtain ⟨y,hy,ho⟩ := lift_space (D := A.D) (S := A.S) (v := A.v) (F := A.F) h.face hq
    rw [← hy,hg]
    exact hf y ho ⟨q,hy.symm⟩
  have hprice (x) (hx : x ∈ W) (hn : 0 ≤ x) :
      -(1-ε) * (s ⬝ᵥ x) ≤ g x + C * (ℓ ⬝ᵥ x) := by
    obtain ⟨y,hy,ho⟩ := lift_space (D := A.D) (S := A.S) (v := A.v) (F := A.F) h.face hx
    rw [← hy] at hn ⊢
    rw [hg,h.leaf_eval,old_eval]
    exact hb y ho hn
  have hr (j) (hj : 0 < A.w j) (i) (hi : i ∈ O) : r j i = 0 ∨ 1 ≤ r j i := by
    obtain ⟨k,rfl,hk⟩ := old_cases (D := A.D) (v := A.v) hi
    unfold r M
    rw [T_old hk,← realVec_mulVec,realVec_apply]
    have hk' : 0 ≤ (A.D *ᵥ A.r j) k := h.cone j hj k
    exact_mod_cast (show (A.D *ᵥ A.r j) k = 0 ∨ 1 ≤ (A.D *ᵥ A.r j) k by omega)
  have hs : Old O s := leaves_old fun i ↦ h.leaves _ i.property
  have hc : ∑ j, A.w j * (ℓ ⬝ᵥ r j) ≤ 2 := by
    simp only [ℓ,r,M,old_eval]
    exact h.budget
  obtain ⟨B,hB,hvalid,hsize⟩ := tangent (unit_inside c.unit _) hl hs
    (old_loss h.prices) hC he hprice h.weights hr
    (fun j hj ↦ (h.leaf_eval _).trans (h.units j hj)) hc
  let E := univ.filter fun i : A.ι ↦ Sum.inl i ∈ B
  have heq (y) : Positive.survives B (M y) ↔ A.survives E y := by
    constructor
    · intro hy i hi
      have hi' := (mem_filter.mp hi).2
      exact (T_old (F := A.F) (y := y)
        (show (realMat A.D *ᵥ A.v) i = 0 from hB hi')).symm.trans (hy _ hi')
    intro hy j hj
    obtain ⟨i,rfl,hi⟩ := old_cases (hB hj)
    exact (T_old hi).trans (hy i (mem_filter.mpr ⟨mem_univ _,hj⟩))
  refine ⟨E,fun i hi ↦ hB (mem_filter.mp hi).2,?_,?_⟩
  · intro y hy hn hz
    rw [← hg]
    exact hvalid _ (in_space hy) hn ((heq y).mpr hz)
  rw [mul_comm (2:ℝ)]
  exact hsize.trans_eq (sum_congr rfl fun j _ ↦ if_congr (heq _) rfl rfl)

end TangentInstance

theorem roundingPrices : RoundingPrices := by
  intro A C ε h hC hp he hw
  have main (f : ∀ k, (Fin (A k).n → ℝ) →ₗ[ℝ] ℝ)
      (hf : ∀ k, (A k).integral (f k))
      (hb : ∀ k y, (A k).onFace y → 0 ≤ (A k).tight y →
        -(1-ε) * (A k).leafSum y ≤ f k y + C * (A k).oldPrice y) :
      RoundedOnFace A C ε f := by
    choose E hv hgood hsize using fun k ↦ (h k).round hC he (hf k) (hb k)
    refine ⟨E,hv,hgood,hsize,tendsto_atTop.mpr fun b ↦ ?_⟩
    filter_upwards [tendsto_atTop.mp hw ((b + 2*C) / ε)] with k hk
    apply le_trans _ (hsize k)
    rw [div_le_iff₀ hp,mul_comm _ ε] at hk
    linarith
  refine ⟨main,?_⟩
  intro t ht hb
  obtain ⟨E,hv,hgood,hsize,hd⟩ := main (fun k ↦ t k - (A k).leafSum) ht
    (fun k y ho hn ↦ by
      rw [LinearMap.sub_apply]
      linarith [hb k y ho hn])
  exact ⟨E,hv,fun k y ho hn hz ↦ sub_nonneg.mp (hgood k y ho hn hz),hsize,hd⟩

end GroupOptimization.TrimodularIP
