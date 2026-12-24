import TrimodularIP.Algorithm.BasisExtension

/-!
# Lemma 3.3(a) · Integrality of compatible LP branches

Every tight extension of the specified independent rows has determinant
divisible by p. Compatibility places its integer right hand side in the
basis lattice. This reuses the calculation from Proposition 2.3.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Function PrimeBasis Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {v : Fin n → ℝ}
  {J : Finset ι} {b μ : ι → ℤ} {p : ℤ}
  {B : Matrix (Fin n) (Fin n) ℤ} {H : Fin n → ℤ}

theorem dependence_det (hp : p = 2 ∨ p = 3) (hb : |B.det| ≤ 3) (hn : B.det ≠ 0)
    (he : ∃ i, ¬ p ∣ H i) (hk : ∀ x, p ∣ H ⬝ᵥ (B *ᵥ x)) :
    |B.det| = p := by
  obtain ⟨i,hi⟩ := he
  have hd := hk (B.adjugate *ᵥ Pi.single i 1)
  rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul,dotProduct_single,mul_one] at hd
  have hprime : Prime p := by rcases hp with rfl|rfl <;> norm_num
  have hh : p ∣ B.det := (hprime.dvd_mul.mp hd).resolve_right hi
  rcases le_total 0 B.det with h|h
  · rw [abs_of_nonneg h] at hb ⊢
    rcases hp with rfl|rfl <;> omega
  rw [abs_of_nonpos h] at hb ⊢
  rcases hp with rfl|rfl <;> omega

theorem Dependence.restrict_dot (h : X.Dependence J p μ)
    {f : Fin n → ι} (hf : Injective f) (hj : (J : Set ι) ⊆ Set.range f)
    (z : Fin n → ℤ) (y : ι → ℤ) (he : ∀ j, f j ∈ J → z j = y (f j)) :
    (μ ∘ f) ⬝ᵥ z = μ ⬝ᵥ y := by
  refine Fintype.sum_of_injective f hf (fun i ↦ μ (f i) * z i) (fun j ↦ μ j * y j) ?_ ?_
  · intro i hi
    rw [h.supported i (fun h' ↦ hi (hj h')),zero_mul]
  intro i
  by_cases hi : f i ∈ J
  · rw [he i hi]
  simp [h.supported _ hi]

theorem compatible_vertex
    (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (hp : p = 2 ∨ p = 3) (hj : LinearIndepOn ℝ (realMat X.Q).row (J : Set ι))
    (hμ : X.Dependence J p μ) (hb : Pattern J b) (hc : X.Compatible J p μ b)
    (hf : X.Face J b v) (hv : X.Vertex v) : IntegralPoint v := by
  obtain ⟨f,hi,hJ,ht,hn⟩ := hv.extend hj (hf.tight hb)
  let B := X.Q.submatrix f id
  let H := μ ∘ f
  have he : ∃ j, ¬ p ∣ H j := by
    obtain ⟨k,hk⟩ := hμ.nonzero
    have hk' : k ∈ J := by
      by_contra h
      exact hk (by simp [hμ.supported k h])
    obtain ⟨j,rfl⟩ := hJ hk'
    exact ⟨j,hk⟩
  have hk (x) : p ∣ H ⬝ᵥ (B *ᵥ x) := by
    unfold H
    rw [hμ.restrict_dot hi hJ (B *ᵥ x) (X.Q *ᵥ x) (fun _ _ ↦ rfl)]
    exact hμ.kills x
  have hd := dependence_det hp (hm f) hn he hk
  have hd' (j : Fin n) : ∃ z : ℤ, (realMat B *ᵥ v) j = z := by
    change ∃ z : ℤ, (realMat X.Q *ᵥ v) (f j) = z
    have hj' : X.slack v (f j) = 0 ∨ X.slack v (f j) = 1 := ht ⟨j,rfl⟩
    unfold slack at hj'
    rcases hj' with h|h
    · exact ⟨-X.a (f j),by rw [Int.cast_neg]; linarith⟩
    exact ⟨1 - X.a (f j),by push_cast; linarith⟩
  choose z hz using hd'
  have hz' : realMat B *ᵥ v = realVec z := funext hz
  have hz'' : p ∣ H ⬝ᵥ z := by
    unfold H
    rw [hμ.restrict_dot hi hJ _ (b - X.a) ?_]
    · exact hc.2
    intro j hj'
    apply Int.cast_injective (α := ℝ)
    rw [Pi.sub_apply,Int.cast_sub,← hz,← hf.2 _ hj']
    change (realMat X.Q *ᵥ v) (f j) = _ + (realMat X.Q *ᵥ v) (f j) - _
    exact (add_sub_cancel_left _ _).symm
  obtain ⟨x,hx⟩ := (lattice hp hd he hk z).mpr hz''
  exact ⟨x,mulVec_injective_of_det_ne_zero (det_isUnit hn).ne_zero
    (by rw [← realVec_mulVec,hx,hz'])⟩

end GroupOptimization.TrimodularIP.UnitBox
