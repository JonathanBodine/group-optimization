import GeneralDeltaIP.Paper6.PlanarIntegration

/-! # Summing the open boundary demands over the three consecutive intervals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


variable {G : Type} [AddCommGroup G] {T : Menu G}
  {R : ℕ} {lo hi : Triple} {C : Triple → ℤ} {L : Layout}

theorem blocks (f : L.Fits T) (i : Fin 3) :
    L.bucket (range (L.p+L.m)) i = Ico ((data L).cut i) ((data L).cut i + L.d i) := by
  rw [f.size]
  ext k
  rw [Layout.bucket,mem_filter,mem_range,mem_Ico,Layout.block]
  fin_cases i <;> simp [Data.cut,data] <;> split_ifs <;> simp <;> omega

theorem rim_close (f : L.Fits T) :
    (data L).rim (L.d 0 + L.d 1 + L.d 2) = (data L).rim 0 := by
  rw [← f.size]
  simp [Data.rim,Data.cell,data]

theorem next_anchor (f : L.Fits T) (i : Fin 3) :
    (data L).rim ((data L).cut i + L.d i) = (data L).anchor (i+1) := by
  fin_cases i
  · change (data L).rim (0 + L.d 0) = (data L).rim (L.d 0)
    rw [zero_add]
  · rfl
  exact rim_close f

theorem boundary_eq (f : L.Fits T) (y : (data L).Face → ℤ) (i : Fin 3) :
    (data L).boundary ((data L).mesh.gradient y) i =
      y ((data L).anchor (i+1)) - y ((data L).anchor i) := by
  let z := (data L).mesh.gradient y
  change net L.gadget.tail L.gadget.head z (i.castAdd L.n) = _
  erw [L.public_net z i]
  let t := fun j ↦ y ((data L).rim j)
  have eq : (∑ k ∈ range (L.p+L.m),
      net tail head (L.expand z) (.inl k) * unit (L.block k) i) =
      ∑ k ∈ L.bucket (range (L.p+L.m)) i, (t (k+1) - t k) := by
    rw [Layout.bucket,sum_filter]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [unit,mul_ite,mul_one,mul_zero]
    exact congrArg (fun v : ℤ ↦ if L.block k = i then v else 0) (rim_net L y k)
  rw [eq,blocks f,sum_Ico_eq_sub _ (Nat.le_add_right _ _),sum_range_sub,sum_range_sub]
  unfold t
  rw [next_anchor f]
  unfold Data.anchor
  ring

theorem base_zero (f : L.Fits T) : (data L).base ∈ W :=
  (f.admits (show Slots L.p L.m (range L.p) from
    ⟨range_mono (by omega),card_range L.p⟩)).1

theorem shift_diff (f : L.Fits T) (i : Fin 3) :
    (data L).shift (i+1) - (data L).shift i = (data L).base i := by
  have s : (data L).base 0 + (data L).base 1 + (data L).base 2 = 0 := base_zero f
  fin_cases i
  · change (data L).base 0 - 0 = (data L).base 0; ring
  · change (data L).base 0 + (data L).base 1 - (data L).base 0 = (data L).base 1; ring
  change 0 - ((data L).base 0 + (data L).base 1) = (data L).base 2
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
