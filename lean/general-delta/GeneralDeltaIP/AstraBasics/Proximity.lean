import GeneralDeltaChallenges.AstraNarrow
import GeneralDeltaIP.AstraBoxes.Theorem
import GeneralDeltaIP.Paper1.Local

/-! # Proximity in a real relaxation with bounded primitive circuits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.RawBox

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Circuits GroupConstrainedIP.Certificates Module

variable {I : RawBox} {r n g C : ℕ} {A : Mat ℤ r I.n}

/-- Rational points in the real span are already in the rational span. -/
theorem in_span (M : Mat ℤ r n) (x : Vec ℚ n) :
    ratVec ℝ x ∈ columns Mᵀ ↔ x ∈ Cap.rowSpace M := by
  constructor
  · rintro ⟨w, hw⟩
    change realMat Mᵀ *ᵥ w = _ at hw
    rw [← Binary.dual_dual (Cap.rowSpace M), Cap.dual_rowSpace]
    intro y hy
    change y ⬝ᵥ x = 0
    change overQ M *ᵥ y = 0 at hy
    have h : ratVec ℝ y ᵥ* realMat Mᵀ = 0 := by
      change ratVec ℝ y ᵥ* (realMat M)ᵀ = 0
      rw [vecMul_transpose]
      have t := congrArg (ratVec ℝ) hy
      simpa [funext_iff, ratVec, mulVec, dotProduct, realMat, overQ] using t
    have e : ratVec ℝ y ⬝ᵥ ratVec ℝ x = 0 := by
      rw [← hw, dotProduct_mulVec, h, zero_dotProduct]
    have z : ((y ⬝ᵥ x : ℚ) : ℝ) = 0 := by simpa [ratVec, dotProduct] using e
    exact_mod_cast z
  · have h : Cap.rowSpace M = LinearMap.range (overQ Mᵀ).mulVecLin := by
      rw [range_mulVecLin]
      rfl
    rw [h]
    rintro ⟨y,rfl⟩
    refine ⟨ratVec ℝ y, ?_⟩
    ext
    simp [ratVec, mulVec, dotProduct, realMat, overQ]

theorem feasible_iff (ha : Cap.Presents A I.space) (y : Vec ℤ I.n) :
    I.Relax A (intVec ℝ y) ∧ evaluate I.L.γ y = I.L.r ↔ I.Feasible y := by
  have b : RealIntervals I.lower I.upper (intVec ℝ y) ↔ Within I.lower I.upper y := by
    simp [RealIntervals, Within, intVec]
  have a : ratVec ℝ (intVec ℚ y - I.a.val) = intVec ℝ y - ratVec ℝ I.a.val := by
    ext; simp [ratVec, intVec]
  rw [Feasible, Relax, b, ← a, in_span, ha.2, and_assoc]

theorem prox (ha : Cap.Presents A I.space) (hg : I.L.m ≤ g) (hc : I.CircuitBound C)
    (p : Vec ℚ I.n) (x : Vec ℝ I.n) (hx : I.Relax A x)
    (hm : ∀ y, I.Relax A y → ratVec ℝ p ⬝ᵥ x ≤ ratVec ℝ p ⬝ᵥ y)
    (hf : ∃ z, I.Feasible z) :
    ∃ z, I.Feasible z ∧ (∀ y, I.Feasible y → evaluate p z ≤ evaluate p y) ∧
      ∀ j, |(z j : ℝ) - x j| ≤ (I.radius g C : ℝ) := by
  have box (y) : I.Relax A y ↔ y - x ∈ columns Aᵀ ∧ RealIntervals I.lower I.upper y := by
    apply and_congr_left
    intro _
    exact ⟨fun h ↦ by simpa using (columns Aᵀ).sub_mem h hx.1,
      fun h ↦ by simpa using (columns Aᵀ).add_mem h hx.1⟩
  have good := hf.imp fun z h ↦ (feasible_iff ha z).mpr h
  obtain ⟨z,⟨hz,ho⟩,hb⟩ := Distance.proximity I.L.γ p I.L.r _ x hx hm
    (LinearMap.id (R := ℝ)) (U := columns Aᵀ) ⟨_,_,rfl⟩ (fun _ ↦ C)
    (fun f h ↦ ⟨f,1,one_pos,by simp,fun j ↦ by
      change |(f j : ℝ)| ≤ _
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast hc A ha f h j⟩) _ _ box good
  refine ⟨z,(feasible_iff ha _).mp hz,fun y h ↦ ho y ((feasible_iff ha y).mpr h),fun j ↦
    (hb j).trans (Nat.cast_le.mpr ?_)⟩
  have eq : finrank ℝ (columns Aᵀ) = finrank ℚ I.space := by
    rw [Distance.columns_rank, rank_eq_finrank_span_cols, ← ha.2]
    rfl
  have e : Fintype.card I.L.G = I.L.m :=
    (Fintype.card_congr I.L.e.symm).trans (Fintype.card_fin _)
  rw [radius, eq, e]
  exact Nat.mul_le_mul_right C (by omega)

theorem price (x : Vec ℤ I.n) : evaluate (whole (-I.c)).val x = -(I.c ⬝ᵥ x : ℤ) := by
  simp [evaluate, whole_val, intVec, dotProduct, mul_comm]

theorem proximity : Proximity := by
  intro g C _ I hg hc r A ha x hx hm hf
  have h : ratVec ℝ (whole (-I.c)).val = -intVec ℝ I.c := by
    ext; simp [whole_val, intVec, ratVec]
  obtain ⟨z,hz,ho,hb⟩ := prox ha hg hc (whole (-I.c)).val x hx
    (fun y hy ↦ by rw [h, neg_dotProduct, neg_dotProduct, neg_le_neg_iff]; exact hm y hy) hf
  refine ⟨z,⟨hz,fun y hy ↦ ?_⟩,hb⟩
  have e := ho y hy
  rw [price, price, neg_le_neg_iff] at e
  exact_mod_cast e

end GroupOptimization.GeneralDeltaIP.Astra.RawBox
