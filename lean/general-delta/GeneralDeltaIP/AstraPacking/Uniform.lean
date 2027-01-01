import GeneralDeltaIP.AstraPacking.WholeGrid

/-! # Theorem 17.11. Uniform splitting, small lifts and width transfer -/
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

theorem wide {S : Set (Fin r → ℝ)} (g : Contains S m) : Wide (convexHull ℝ S) m := by
  obtain ⟨A,u,k⟩ := g
  intro a ha
  have nz : a ᵥ* A ≠ 0 := by
    intro e
    have z : realGain a ᵥ* realMatrix A = 0 := by
      funext j
      simpa [vecMul,dotProduct,realGain,realMatrix] using
        congrArg (fun v : ℤ ↦ (v : ℝ)) (congrFun e j)
    rw [← zero_vecMul (realMatrix A)] at z
    have t := Matrix.vecMul_injective_iff_isUnit.mpr u z
    exact ha (funext fun i ↦ by simpa [realGain] using congrFun t i)
  obtain ⟨j,e⟩ := Function.ne_iff.mp nz
  have h : (1 : ℝ) ≤ |((a ᵥ* A) j : ℝ)| := by
    exact_mod_cast (Int.add_one_le_of_lt (abs_pos.mpr e))
  let v : Fin r → ℕ := Pi.single j m
  let p := realMatrix A *ᵥ (fun i ↦ (v i : ℝ))
  have ep : realGain a ⬝ᵥ p = ((a ᵥ* A) j : ℝ) * m := by
    unfold p
    rw [dotProduct_mulVec]
    simp [v,Pi.single_apply,dotProduct,vecMul,realGain,realMatrix,mul_ite]
  have a0 : (0 : Fin r → ℝ) ∈ convexHull ℝ S :=
    subset_convexHull ℝ S (by have := k 0 (by simp);simpa [← Pi.zero_def] using this)
  have ap : p ∈ convexHull ℝ S :=
    subset_convexHull ℝ S (k _ (by intro i;simp [v,Pi.single_apply];split <;> simp))
  have b : (m : ℝ) ≤ |realGain a ⬝ᵥ p| := by
    rw [ep,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ m by positivity)]
    exact le_mul_of_one_le_left (by positivity) h
  rcases le_abs.mp b with d|d
  · exact ⟨p,ap,0,a0,by rwa [sub_zero]⟩
  exact ⟨0,a0,p,ap,by rwa [zero_sub,dotProduct_neg]⟩

theorem transfer (hr : 0 < r) (lift : SmallLift r d) : Transfer r d := by
  intro Q hQ K _
  obtain ⟨H,hH,step⟩ := whole hr hQ lift
  obtain ⟨n,hn⟩ := exists_nat_gt K
  refine ⟨H*(n+1 : ℕ),by positivity,?_⟩
  intro N h T W st hw
  exact (wide (step T W (Nat.succ_pos _) st hw)).lower
    (hn.le.trans (by exact_mod_cast Nat.le_succ n))

end Grid

theorem uniform : Uniform := by
  intro k d hk hd
  obtain ⟨B,pos,t⟩ := generalSplitting k d hd
  refine ⟨⟨B,pos,?_⟩,generalLift k d hd,Grid.transfer hk (generalLift k d hd)⟩
  intro N h r T W le b
  have split := t T W le b.tu b.full b.pivot b.bound
  refine ⟨split,?_⟩
  intro u p q n bin ker prim gain large
  obtain ⟨v,j,a,c,e,f,hv⟩ := (cutEquivalence T W pos).mpr split u p q n ker prim gain large
  exact ⟨v,j,a,c,e,f,fun i ↦ by have := bin i;have := hv i;omega⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking