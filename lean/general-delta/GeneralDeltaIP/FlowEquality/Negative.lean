import GeneralDeltaIP.FlowEquality.Gauge

/-! # The support of a nonzero off-diagonal coefficient has a negative walk -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V U K : Type} [Fintype U] [Field K] [Algebra ℂ K]

private theorem gauge_obstruction {P Q : Matrix U (State V) K} {Z : Matrix U U K}
    {x : State V} {a b : K} {c : U → K}
    (h : Representation P Q Z x a b c) (d : Derivation ℂ K K) (kill : d b = 0)
    (σ : State V → K) (ρ : U → K) (flip : σ (mate x) = -σ x)
    (dp : ∀ i y, d (P i y) = -(ρ i + σ y) * P i y)
    (dq : ∀ i y, d (Q i y) = -(ρ i + σ y) * Q i y)
    (dz : ∀ i j, d (Z i j) = -(ρ i + ρ j) * Z i j) :
    2 * σ x * b = 0 := by
  let v : U → K := fun i ↦ ρ i * c i - σ x * c i - d (c i)
  have zv (i) : (Z *ᵥ v) i = -((Z.map d *ᵥ c) i) -
      (ρ i + σ x) * (Z *ᵥ c) i - (Z *ᵥ (d ∘ c)) i := by
    simp only [v,mulVec,dotProduct,← sum_neg_distrib,Finset.mul_sum,← sum_sub_distrib,
      Matrix.map_apply,dz,Function.comp_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  apply (h.free (d a) (2 * σ x * b) _).2
  refine ⟨v,?_⟩
  ext i
  have m := congrFun (h.derive d) i
  have e := congrFun h.eqn i
  rw [mulVecLin_apply,zv]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
    Matrix.map_apply,kill,dp,dq,flip] at m e ⊢
  rw [e] at m
  linear_combination m

theorem activeNegative : ActiveNegative := by
  intro V I G _ _ _ w f γ τ j s δ basis fixed x a b c rep nz
  by_contra good
  obtain ⟨σ,live,flip,equal⟩ := signs (K := Fn V I) f _ good
  let d := gauge f δ σ
  have kill : d b = 0 := by
    unfold d
    rw [gauge_apply]
    apply sum_eq_zero
    intro e _
    cases e with
    | inr v =>
      have eq : σ (v,false) = -σ (v,true) := flip (v,true)
      simp [leftEnd,rightEnd,eq]
    | inl i =>
      by_cases z : δ (.inl i) b = 0
      · rw [z,mul_zero]
      have eq := equal i (active_mem.mpr ⟨i,Or.inl rfl,z⟩)
        (active_mem.mpr ⟨i,Or.inr rfl,z⟩)
      simp [leftEnd,rightEnd,flip,eq]
  have ds : d s = 0 := by simp [d,gauge_apply,fixed]
  let ρ := σ ∘ hole τ
  have deriv (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1) (u : Fn V I)
      (du : d u = 0) (i y) :
      d (expose τ (inv f c) u i y) = -(ρ i + σ y) * expose τ (inv f c) u i y := by
    simp only [expose,of_apply,Derivation.leibniz,scale_fixed du,smul_eq_mul,
      show d (inv f c (hole τ i) y) = _ from gauge_inv f δ σ basis c base _ _,ρ,Function.comp_apply]
    ring
  have z (i k) : d (defect f γ τ j s i k) =
      -(ρ i + ρ k) * defect f γ τ j s i k := by
    have r (t : AddChar G ℂ) :
        d (response f γ τ t i k) = -(ρ i + ρ k) * response f γ τ t i k :=
      gauge_inv f δ σ basis _ (baseline γ t) _ _
    simp only [defect,residual_apply,map_sub,Derivation.leibniz,ds,r,scale_fixed ds,smul_eq_mul]
    ring
  have no := gauge_obstruction rep d kill σ ρ (flip x)
    (deriv _ (fun _ ↦ rfl) 1 (by simp)) (deriv _ (baseline γ j) s ds) z
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (live x)) nz) no

end GroupOptimization.GeneralDeltaIP.Flow.Equality
