import GeneralDeltaIP.FlowTariff.Density
import GeneralDeltaIP.CertifiedLP.Results

/-! # Both auxiliary programs have bounded objectives and small matrices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

private theorem scaled {W J : Type} [Fintype J] {P : Problem W J}
    {r : ℤ} (pos : 0 < r) {x : J → ℤ} (ok : P.A *ᵥ x ≤ r • P.b) :
    ∃ y : J → ℚ, P.A.map (Int.castRingHom ℚ) *ᵥ y ≤ (fun i ↦ (P.b i : ℚ)) := by
  refine ⟨fun j ↦ (x j : ℚ) / r, fun i ↦ ?_⟩
  have h : ∑ j, P.A i j * x j ≤ r * P.b i := ok i
  simp only [mulVec,dotProduct,Matrix.map_apply,Int.coe_castRingHom,← mul_div_assoc,
    ← Finset.sum_div]
  rw [div_le_iff₀ (show (0:ℚ) < r by exact_mod_cast pos),mul_comm (P.b i : ℚ)]
  exact_mod_cast h

theorem no_ray (f : I → Dart V) (c : I → ℤ) (trial : Bool)
    (x : Col V I → ℚ) (h : (model f c trial).A.map (Int.castRingHom ℚ) *ᵥ x ≤ 0) :
    (Int.castRingHom ℚ ∘ (model f c trial).c) ⬝ᵥ x ≤ 0 := by
  rw [objective]
  split
  · have ht := h (.inl true)
    rw [cap_row] at ht
    simpa [cap] using ht
  apply sum_nonpos
  intro i _
  have hi := h (.inr (.inr (i,i,false)))
  rw [bound_row] at hi
  simpa [factor,slope] using hi

theorem trial_ok (f : I → Dart V) (c : I → ℤ) : (model f c true).Ok := by
  let t := -(∑ i, |c i|)
  have nn : t ≤ 0 := neg_nonpos.mpr (sum_nonneg fun _ _ ↦ abs_nonneg _)
  let x := point t (0 : V → ℤ) (0 : I → V → ℤ) (0 : I → I → ℤ)
  have ctl : Control f x := by
    constructor <;> intros <;> simp [x,point,level,charge]
  refine ⟨scaled (r := 1) (x := x) (by norm_num) ((primal_iff _).mpr
    ⟨⟨nn,by simp⟩,ctl,?_⟩),no_ray f c true⟩
  intro i
  have h := single_le_sum (f := fun i ↦ |c i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  have p : price x = 0 := rfl
  rw [lhs,p,dotProduct_zero]
  simpa [x,point,rate,charge] using
    (show t ≤ c i from (neg_le_neg h).trans (neg_abs_le _))

theorem final_ok (f : I → Dart V) (c : I → ℤ)
    (loc : ∀ x, bits x → flux f x = 0 → 0 ≤ c ⬝ᵥ x) : (model f c false).Ok := by
  obtain ⟨Z,h⟩ := optimalPair (model f c true) (trial_ok f c)
  obtain ⟨pos,sign,_,valid,tight,live⟩ := optimalDensity f c Z h
  have zero : rate Z.x = 0 := by
    refine sign.antisymm (le_of_not_gt ?_)
    intro neg
    have bound := cutCone _ _ c valid (fun x _ ↦ loc x)
    exact (mul_neg_of_neg_of_pos neg (live neg)).not_ge (tight ▸ mul_nonneg pos.le bound)
  obtain ⟨_,ctl,main⟩ := (primal_iff _).mp h.primal
  exact ⟨scaled pos ((primal_iff _).mpr ⟨⟨sign,fun _ ↦ zero⟩,ctl,main⟩),no_ray f c false⟩

omit [Fintype V] [Fintype I] in
theorem small (f : I → Dart V) (c : I → ℤ) (b : Bool) : (model f c b).Small 2 := by
  rintro (d|j|⟨i,j,d⟩) (k|v|⟨l,v⟩|⟨l,k⟩)
  all_goals
    apply Nat.size_le.mpr
    simp only [model, Matrix.of_apply, entry, cap, Values, Dart.val, Pi.sub_apply,
      atom, sgn, u, slope, factor, axis]
    first | decide | split_ifs <;> norm_num

theorem auxiliary : Auxiliary := fun f c ↦ ⟨trial_ok f c,final_ok f c,small f c⟩

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
