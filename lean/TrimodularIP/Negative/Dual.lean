import TrimodularIP.Negative.Pack

/-!
# Weighted packing duality

We use one LP with two different reward functions. The first prices a
pure class on a face. The second simultaneously rewards charged circuits
and the absolute gain on neutral circuits.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a b q : ι → ℤ} {x : ι → ℝ} {c : (ι → ℝ) →ₗ[ℝ] ℝ}

variable [Fintype (Dir V)] {w : Dir V → ℝ}

theorem Fits.weight (hw : Fits x w) : (∑ q, w q) ≤ ∑ i, x i := by
  apply le_trans _ (sum_le_sum (s := univ) (f := load w) (g := x) fun i _ ↦ hw.le i)
  simp only [load, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro q _
  rw [← mul_sum]
  exact le_mul_of_one_le_right (hw.nn q) q.total_ge_one

/-- Nonnegative covering row, with equality of primal and dual values.
The bound of 30 on the rewards includes both applications. -/
theorem dual (hx : 0 ≤ x) (R : Dir V → ℝ) (hr : ∀ q, R q ≤ 30) :
    ∃ (w : Dir V → ℝ) (b : ι → ℝ), Fits x w ∧ 0 ≤ b ∧
      (∀ q : Dir V, R q ≤ b ⬝ᵥ realVec q.vec) ∧
      b ⬝ᵥ x = ∑ q, w q * R q := by
  let A : (Dir V → ℝ) →ₗ[ℝ] (ι ⊕ Dir V → ℝ) :=
    LinearMap.pi fun i ↦ i.elim
      (fun j ↦ (LinearMap.proj j).comp (loadMap V))
      (fun q ↦ -(LinearMap.proj q))
  let d := Sum.elim x (0 : Dir V → ℝ)
  have h0 : A 0 ≤ d := by
    rw [map_zero]
    rintro (i|q)
    · exact hx i
    · exact le_rfl
  have fit (v) (hv : A v ≤ d) : Fits x v :=
    ⟨fun q ↦ neg_nonpos.mp (hv (.inr q)),fun i ↦ hv (.inl i)⟩
  have bound (v) (hv : A v ≤ d) : row R v ≤ (∑ i, x i) * 30 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (fit v hv).weight (by norm_num : (0:ℝ) ≤ 30))
    change R ⬝ᵥ v ≤ _
    rw [dotProduct_comm, sum_mul]
    exact sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hr q) ((fit v hv).nn q)
  obtain ⟨w,u,hw,hu,he,ho,_⟩ := finiteLPDuality A d (row R) ⟨0,h0⟩ ⟨_,bound⟩
  let b := u ∘ Sum.inl
  let e := u ∘ Sum.inr
  refine ⟨w,b,fit w hw,fun i ↦ hu (.inl i),?_,?_⟩
  · intro q
    let v : Dir V → ℝ := Pi.single q 1
    have h := he v
    rw [dotProduct, Fintype.sum_sum_type] at h
    change b ⬝ᵥ load v + e ⬝ᵥ (-v) = R ⬝ᵥ v at h
    have hv : load v = realVec q.vec := by simp [load,v,Pi.single_apply,ite_smul]
    rw [hv,dotProduct_neg,dotProduct_single_one,dotProduct_single_one] at h
    have hn : 0 ≤ e q := hu (.inr q)
    linarith
  · change R ⬝ᵥ w = u ⬝ᵥ d at ho
    rw [dotProduct_comm R] at ho
    simp only [dotProduct, Fintype.sum_sum_type] at ho
    change w ⬝ᵥ R = b ⬝ᵥ x + e ⬝ᵥ 0 at ho
    rw [dotProduct_zero,add_zero] at ho
    exact ho.symm

theorem Cap.price {p : Dir V → Prop} {B : ℝ} (h : Cap x p B) (hx : 0 ≤ x) :
    ∃ b : ι → ℝ, 0 ≤ b ∧ b ⬝ᵥ x ≤ B ∧
      ∀ q : Dir V, p q → 1 ≤ b ⬝ᵥ realVec q.vec := by
  obtain ⟨w,b,hw,hb,hc,he⟩ := dual hx (fun q ↦ if p q then 1 else 0)
    (by intro q; split <;> norm_num)
  refine ⟨b,hb,?_,fun q hq ↦ by simpa [hq] using hc q⟩
  rw [he]
  simpa [cut,mul_ite] using h _ (hw.cut p) (fun _ hq ↦ (cut_pos.mp hq).2)

end GroupOptimization.TrimodularIP.Negative
