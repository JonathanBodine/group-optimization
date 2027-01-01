import GeneralDeltaIP.AstraPacking.IntegralColumns

/-! # A full integer grid of comparable size, without a margin hypothesis -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Grid

variable {d k L Q : ℕ} {ε : ℝ}
  {A : Matrix (Fin r) (Fin r) ℤ}

def Contains (S : Set (Fin r → ℝ)) (m : ℕ) :=
  ∃ A : Matrix (Fin r) (Fin r) ℤ, IsUnit (realMatrix A) ∧
    ∀ a : Fin r → ℕ, (∀ i, a i ≤ m) → realMatrix A *ᵥ (fun i ↦ (a i : ℝ)) ∈ S

theorem unit (nz : A.det ≠ 0) (hl : 0 < L) (hq : 0 < Q) :
    IsUnit (realMatrix ((L : ℤ) • (Q : ℤ) • A)) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  change (((L : ℤ) • (Q : ℤ) • A).map fun v ↦ (v : ℝ)).det ≠ 0
  rw [← Int.cast_det,det_smul,det_smul]
  exact_mod_cast mul_ne_zero (pow_ne_zero _ (by positivity : (L : ℤ) ≠ 0))
    (mul_ne_zero (pow_ne_zero _ (by positivity : (Q : ℤ) ≠ 0)) nz)

theorem points (hr : 0 < r) (hm : 0 < m) (hl : 0 < L) (hq : 0 < Q)
    (hε : 0 < ε) (x : Fin r → Fin N → ℝ)
    (cols : ∀ i, (∀ j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ realMatrix T *ᵥ x i = 0 ∧
      realGain (A.col i) = (ε/(r*L*Q)/m) • (realMatrix W *ᵥ x i))
    (a : Fin r → ℕ) (ha : ∀ i, a i ≤ m) :
    ∃ y : Fin N → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ ε) ∧ realMatrix T *ᵥ y = 0 ∧
      realMatrix W *ᵥ y = (L : ℝ) • realGain ((Q : ℤ) • A *ᵥ (fun i ↦ (a i : ℤ))) := by
  let t := ε / (r*m)
  have pos : 0 ≤ t := by unfold t;positivity
  refine ⟨∑ i, ((a i : ℝ)*t) • x i, fun j ↦ ?_,?_,?_⟩
  · simp only [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul]
    refine ⟨sum_nonneg fun i _ ↦ mul_nonneg (by positivity) ((cols i).1 j).1,?_⟩
    calc
      _ ≤ ∑ _i : Fin r, (m : ℝ)*t := sum_le_sum fun i _ ↦
        (mul_le_of_le_one_right (by positivity) ((cols i).1 j).2).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast ha i) pos)
      _ = ε := by simp [nsmul_eq_mul,t];field_simp
  · rw [mulVec_sum]
    exact sum_eq_zero fun i _ ↦ by rw [mulVec_smul,(cols i).2.1,smul_zero]
  rw [mulVec_sum]
  funext j
  have term (i : Fin r) : (realMatrix W *ᵥ ((a i : ℝ)*t) • x i) j =
      (L : ℝ) * (Q * ((A j i : ℝ) * a i)) := by
    have e : (A j i : ℝ) = ε/(r*L*Q)/m * (realMatrix W *ᵥ x i) j := congrFun (cols i).2.2 j
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,e]
    unfold t
    field_simp
  simp only [Finset.sum_apply]
  simp only [term]
  simp only [Pi.smul_apply,smul_eq_mul,realGain,mulVec,dotProduct,Int.cast_mul,
    Int.cast_sum,Int.cast_natCast,Finset.mul_sum]

theorem whole (hr : 0 < r) (hq : 0 < Q) (lift : SmallLift r d) :
    ∃ H : ℝ, 0 < H ∧ ∀ {N h m : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), 0 < m → BoundedStack T W d →
      Wide (continuousGains T W) (H*m) → Contains (sites T W univ Q) m := by
  obtain ⟨ε,L,hε,hL,solve⟩ := lift
  obtain ⟨H,hH,build⟩ := basis r (show 0 < ε/(r*L*Q) by positivity)
  refine ⟨H,hH,?_⟩
  intro N h m T W hm st wide
  obtain ⟨A,x,nz,cols⟩ := build T W hm st wide
  refine ⟨_,unit nz hL hq,?_⟩
  intro a ha
  let v := A *ᵥ (fun i ↦ (a i : ℤ))
  obtain ⟨y,u,b,e⟩ := points hr hm hL hq hε x cols a ha
  obtain ⟨z,w,t,g⟩ := solve T W le_rfl st y ((Q : ℤ) • v) u b e
  rw [smul_comm] at g
  refine ⟨_,⟨z,by simp [On],w,t,g⟩,?_⟩
  rw [show (fun i ↦ (a i : ℝ)) = realGain (fun i ↦ (a i : ℤ)) by ext;simp [realGain]]
  rw [real_image,smul_mulVec,smul_mulVec,smul_comm]

end Grid
end GroupOptimization.GeneralDeltaIP.AstraPacking