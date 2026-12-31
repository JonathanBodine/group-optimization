import GeneralDeltaIP.RaiseSheet.Core
import GeneralDeltaIP.RaiseSheet.Padding

/-! # Lifting a sheet model to its original columns

Extend the literal terms and the regular part by zero. The height
coefficients and the chart stay unchanged. Moving each anchor by
the column embedding preserves its bound and its pinning property.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset RaiseSheet

theorem raiseSheet : RaiseSheet := by
  intro N h d l H T F D
  let f := F.orderEmbOfFin rfl
  let _ := D.finite
  refine ⟨{
    V := D.V
    core := D.core.image f
    subset := ?_
    regular := (fits_image D.core).mp D.regular
    chart := D.chart
    good := D.good
    ref := D.ref
    term := fun v ↦ pad F (D.term v)
    anchor := fun v ↦ (D.anchor v).image f
    size := fun v ↦ card_image_le.trans (D.size v)
    word := ?_
    read := ?_ }⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact F.orderEmbOfFin_mem rfl j
  · intro i X ok
    obtain ⟨_, box, ker⟩ := D.word i X ok
    dsimp only
    rw [← map_sum]
    exact word box ker
  intro x hx
  have hy : Cone (restrictCols F T) univ (x ∘ f) :=
    ⟨fun i hi ↦ (hi (mem_univ i)).elim, fun _ ↦ hx.2.1 _, (restrict_real T hx.1).trans hx.2.2⟩
  obtain ⟨u, p, hu, le, eq, nn, pos, pin, rise⟩ := D.read _ hy
  refine ⟨pad F u, p, cone hu, ?_, ?_, nn, pos, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ F
    · obtain ⟨j, rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
      rw [at_col]
      exact le j
    exact (off u i hi).trans_le (hx.2.1 i)
  · have total := congrArg (pad F) eq
    rw [restore hx.1, map_add, map_sum] at total
    simp_rw [scale] at total
    exact total
  · intro v zero
    exact pin v (fun i hi ↦ zero _ (mem_image_of_mem _ hi))
  exact fun box ↦ rise (fun j _ ↦ box _ (F.orderEmbOfFin_mem rfl j))

end GroupOptimization.GeneralDeltaIP.Gain
