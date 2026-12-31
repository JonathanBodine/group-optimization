import GeneralDeltaChallenges.GainSeparation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-! # A separating functional with a prescribed maximum

The nonnegative box contains zero, so the separated gain has strictly
positive value. The symmetric box contains the given preimage of that
gain. Its maximum is therefore positive and can be scaled to one.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Matrix Gain

variable {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)) (a b : ℝ)

private def box : Set (Fin N → ℝ) :=
  Set.Icc (fun _ ↦ a) (fun _ ↦ b) ∩
    {x | On F x} ∩ {x | realMatrix T *ᵥ x = 0}

private theorem continuousRead : Continuous (fun x ↦ realMatrix T *ᵥ x) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : Fin N → ℝ ↦ ∑ j, realMatrix T i j * x j)
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

private theorem compactBox : IsCompact (box T F a b) := by
  have closed : IsClosed {x : Fin N → ℝ | On F x} := by
    simp only [On,Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const
  exact (isCompact_Icc.inter_right closed).inter_right
    (isClosed_eq (continuousRead T) continuous_const)

private theorem convexBox : Convex ℝ (box T F a b) := by
  rintro x ⟨⟨bx,sx⟩,hx⟩ y ⟨⟨by',sy⟩,hy⟩ u v hu hv sum
  refine ⟨⟨convex_Icc _ _ bx by' hu hv sum,fun i hi ↦ ?_⟩,?_⟩
  · simp [sx i hi,sy i hi]
  change realMatrix T *ᵥ (u • x + v • y) = 0
  rw [mulVec_add,mulVec_smul,mulVec_smul,hx,hy,smul_zero,smul_zero,zero_add]

private theorem symmetric {x : Fin N → ℝ} :
    x ∈ box T F (-1) 1 ↔ On F x ∧ realMatrix T *ᵥ x = 0 ∧ (∀ i, |x i| ≤ 1) := by
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,supp⟩,ker⟩
    exact ⟨supp,ker,fun i ↦ abs_le.mpr ⟨lo i,hi i⟩⟩
  rintro ⟨supp,ker,bounds⟩
  exact ⟨⟨⟨fun i ↦ (abs_le.mp (bounds i)).1,fun i ↦ (abs_le.mp (bounds i)).2⟩,supp⟩,ker⟩

private theorem positiveBox {x : Fin N → ℝ} :
    x ∈ box T F 0 b ↔ On F x ∧ Load x b ∧ realMatrix T *ᵥ x = 0 := by
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,supp⟩,ker⟩
    exact ⟨supp,fun i ↦ ⟨lo i,hi i⟩,ker⟩
  rintro ⟨supp,bounds,ker⟩
  exact ⟨⟨⟨fun i ↦ (bounds i).1,fun i ↦ (bounds i).2⟩,supp⟩,ker⟩

theorem gainSeparation : GainSeparation := by
  intro N h r T W F S H nonneg z sz tz bz bad
  let g := (realMatrix W).mulVecLin
  have miss : g z ∉ g '' (box T S 0 H) := by
    rintro ⟨y,hy,eq⟩
    obtain ⟨sy,by',ty⟩ := (positiveBox T S H).mp hy
    exact bad ⟨y,sy,by',ty,eq⟩
  have cont : Continuous g := continuousRead W
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point
    ((convexBox T S 0 H).linear_image g) ((compactBox T S 0 H).image cont).isClosed miss
  have zero : 0 ∈ box T S 0 H :=
    (positiveBox T S H).mpr ⟨fun _ _ ↦ rfl,fun _ ↦ ⟨le_rfl,nonneg⟩,mulVec_zero _⟩
  have pos : 0 < f (g z) := by
    simpa using (below (g 0) ⟨0,zero,rfl⟩).trans above
  have mem := (symmetric T F).mpr ⟨sz,tz,bz⟩
  obtain ⟨v,hv,best⟩ := (compactBox T F (-1) 1).exists_isMaxOn ⟨z,mem⟩
    (f.continuous.comp cont).continuousOn
  have top : 0 < f (g v) := pos.trans_le (best mem)
  refine ⟨(f (g v))⁻¹ • f.toLinearMap,v,(symmetric T F).mp hv,?_,?_,?_⟩
  · exact inv_mul_cancel₀ top.ne'
  · intro x sx tx bx
    change (f (g v))⁻¹ * f (g x) ≤ 1
    rw [inv_mul_le_iff₀ top,mul_one]
    exact best ((symmetric T F).mpr ⟨sx,tx,bx⟩)
  intro y sy by' ty
  have hy := (positiveBox T S H).mpr ⟨sy,by',ty⟩
  exact mul_lt_mul_of_pos_left ((below (g y) ⟨y,hy,rfl⟩).trans above) (inv_pos.mpr top)

end GroupOptimization.GeneralDeltaIP.Terrain
