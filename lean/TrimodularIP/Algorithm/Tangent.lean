import TrimodularIP.Algorithm.PositionCost

/-!
# The tangent cone used in Lemma 3.5

Only a one-sided displacement is needed for the optimality certificate.
The inward constraints on fixed rows must hold with equality.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix Filter Topology
open scoped Classical

variable {ι : Type} {n : ℕ} {X : UnitBox ι n} {v d x : Fin n → ℝ}

def fixedAt (X : UnitBox ι n) (v : Fin n → ℝ) : Set (X.Tight v) :=
  {i | i.val ∈ X.fixed}

def FixedOK (X : UnitBox ι n) (x : Fin n → ℝ) := ∀ i ∈ X.fixed, X.slack x i = 0

def changeAt (X : UnitBox ι n) (v d : Fin n → ℝ) :=
  realMat (X.tightMatrix v) *ᵥ d

theorem changeAt_zero {i : X.Tight v} (hi : X.slack v i.val = 0) :
    X.changeAt v d i = (realMat X.Q *ᵥ d) i.val := by
  change realMat (X.tightMatrix v) i ⬝ᵥ d = _
  rw [tight_sign,ite_eq_left hi]
  rfl

theorem changeAt_one {i : X.Tight v} (hi : X.slack v i.val = 1) :
    X.changeAt v d i = -(realMat X.Q *ᵥ d) i.val := by
  change realMat (X.tightMatrix v) i ⬝ᵥ d = _
  rw [tight_sign,ite_eq_right (by rw [hi]; norm_num),neg_dotProduct]
  rfl

theorem changeAt_fixed (hv : X.Feasible v) (i : X.Tight v) (hi : i ∈ X.fixedAt v) :
    X.changeAt v (x-v) i = X.slack x i.val := by
  have h := hv.2 i.val hi
  rw [changeAt_zero h,mulVec_sub,Pi.sub_apply]
  unfold slack at *
  linarith

structure Tangent (X : UnitBox ι n) (v d : Fin n → ℝ) : Prop where
  lower : 0 ≤ X.changeAt v d
  fixed : ∀ i ∈ X.fixedAt v, X.changeAt v d i = 0

theorem Tangent.component (h : X.Tangent v d) (hv : X.Feasible v) (i : ι) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 ≤ X.slack (v + a • d) i ∧ X.slack (v + a • d) i ≤ 1 := by
  let f := fun a : ℝ ↦ X.slack v i + a * (realMat X.Q *ᵥ d) i
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (X.slack v i)) := by
    have hc : Continuous f := by unfold f; fun_prop
    exact Tendsto.mono_left (by simpa [ContinuousAt,f] using hc.continuousAt (x := 0))
      nhdsWithin_le_nhds
  have lo : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 ≤ f a := by
    rcases (hv.1 i).1.eq_or_lt with he|he
    · let j : X.Tight v := ⟨i,.inl he.symm⟩
      have h0 : 0 ≤ (realMat X.Q *ᵥ d) i := (h.lower j).trans_eq
        (changeAt_zero (i := j) he.symm)
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact add_nonneg (hv.1 i).1 (mul_nonneg (show 0 < a from ha).le h0)
    · filter_upwards [ht (Ioi_mem_nhds he)] with a ha
      exact le_of_lt ha
  have up : ∀ᶠ a in 𝓝[>] (0:ℝ), f a ≤ 1 := by
    rcases (hv.1 i).2.eq_or_lt with he|he
    · let j : X.Tight v := ⟨i,.inr he⟩
      have h1 : (realMat X.Q *ᵥ d) i ≤ 0 := neg_nonneg.mp ((h.lower j).trans_eq
        (changeAt_one (i := j) he))
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (show 0 < a from ha).le h1)).trans (hv.1 i).2
    · filter_upwards [ht (Iio_mem_nhds he)] with a ha
      exact le_of_lt ha
  filter_upwards [lo,up] with a ha hb
  rw [slack_step]
  exact ⟨ha,hb⟩

variable [Fintype ι]

theorem Tangent.step (h : X.Tangent v d) (hv : X.Feasible v) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, X.Feasible (v + a • d) := by
  filter_upwards [eventually_all.mpr (h.component hv)] with a ha
  refine ⟨ha,fun i hi ↦ ?_⟩
  let j : X.Tight v := ⟨i,.inl (hv.2 i hi)⟩
  have he : (realMat X.Q *ᵥ d) i = 0 :=
    (changeAt_zero (d := d) (i := j) (hv.2 i hi)).symm.trans (h.fixed _ hi)
  rw [slack_step,he,mul_zero,add_zero,hv.2 i hi]

theorem Tangent.nonpositive (h : X.Tangent v d) (hv : X.Feasible v) {ℓ : Fin n → ℤ}
    (ho : ∀ x, X.Feasible x → realVec ℓ ⬝ᵥ x ≤ realVec ℓ ⬝ᵥ v) :
    realVec ℓ ⬝ᵥ d ≤ 0 := by
  obtain ⟨a,ha,hpos⟩ := ((h.step hv).and self_mem_nhdsWithin).exists
  have hu := ho _ ha
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,add_le_iff_nonpos_right] at hu
  exact nonpos_of_mul_nonpos_right hu (show 0 < a from hpos)

end GroupOptimization.TrimodularIP.UnitBox
