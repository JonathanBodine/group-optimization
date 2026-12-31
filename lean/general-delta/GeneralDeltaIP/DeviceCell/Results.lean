import GeneralDeltaChallenges.DeviceJoin
import GeneralDeltaIP.CellBound.Results
import GeneralDeltaIP.BlockSimplify.Results
import GeneralDeltaIP.WingCost.Basic

/-! # Applying the cell bound after pinning and retaining a thin label set -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Block Relations Replication Function
open scoped Classical

variable {E M C : Type} [Fintype M] {t : E → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

private theorem pin_cells (cells : Pair.Cells Y t f) (P : Set E) :
    Pair.Cells (center Y P) t f := by
  refine ⟨?_,fun x hx ↦ cells.2.1 _ hx.1,?_⟩
  · intro T x hx
    refine Wing.mem_center_iff.mpr ⟨cells.1 _ _ hx.1,?_⟩
    intro i hi
    simp [Set.indicator,(Wing.mem_center_iff.mp hx).2 i hi]
  intro c
  obtain ⟨W,size,sub⟩ := cells.2.2 c
  exact ⟨W,size,fun x hx ↦ sub x hx.1⟩

theorem cellTest : CellTest := by
  intro E M C _ _ _ t Y f cells I _ P l inj _ four small
  let S := Set.range l
  let e : I ≃ S := Equiv.ofInjective l inj
  let U := center (Y ⊓ LinearMap.ker f) P
  have thin : Pair.SmallCells (project U S) 3 := by
    obtain ⟨g,hg,kill,eq⟩ := Pair.CellMinor.clear (pin_cells cells P) S
    obtain ⟨h,fac⟩ := Pair.CellMinor.factor kill
    have pins : U = center Y P ⊓ LinearMap.ker f := inf_right_comm _ _ _
    refine ⟨C,M,inferInstance,inferInstance,t ∘ Subtype.val,project (center Y P) S,h,
      ?_,Pair.CellMinor.cells_factor hg fac,?_⟩
    · rw [pins,← eq,Pair.CellMinor.factor_project fac]
    intro c
    let A := (t ∘ (Subtype.val : S → E)) ⁻¹' {c}
    have card : Nat.card ↥(e ⁻¹' A) = Nat.card A :=
      Nat.card_congr (e.subtypeEquivOfSubtype (p := (· ∈ A)))
    change Nat.card A ≤ 3
    rw [← card,Nat.card_coe_set_eq]
    exact small c
  have relabel : HasMinor (project U S) (survive (Y ⊓ LinearMap.ker f) P l) := by
    refine ⟨_,_,.refl,e,?_⟩
    rw [copies,project,← Submodule.map_comp]
    rfl
  exact internalTest_hasMinor thin.internalTest relabel four

end GroupOptimization.GeneralDeltaIP.Device
