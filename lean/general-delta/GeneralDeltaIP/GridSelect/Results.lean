import GeneralDeltaIP.GridSelect.Dual
import GeneralDeltaIP.GridSmallCo.Results

/-! # Selecting a circuit away from the marked label -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

/-- The circuit already accounts for at least one unit of nullity, offsetting
the possible rank lost by pinning the marked coordinate in the dual. -/
theorem Circuit.overlap_insert {E : Type} [Fintype E] {U : Space E} {C : Set E}
    (h : Circuit U C) (e : E) :
    overlap U (insert e C) (insert e C)ᶜ ≤ rk (center (dual U) {e}) C := by
  have pin := Outside.pin_rank (dual U) {e} C
  rw [Set.union_comm,Set.singleton_union] at pin
  have one := Capacity.card (dual U) {e}
  rw [Set.ncard_singleton] at one
  have := overlap_add_nullity U (insert e C)
  have := (h.nullity_insert e).1
  omega

theorem selectCircuit : SelectCircuit := by
  intro n k hn hk
  obtain ⟨r,small⟩ := smallCocircuit n k hn hk
  refine ⟨r+1,?_⟩
  intro E _ U e excluded big
  let V := center (dual U) {e}
  have total : rk V Set.univ + rk (dual U) {e} = nullity U Set.univ := by
    rw [nullity_univ]
    exact Height.pinned_rank _ (Set.subset_univ _)
  have one := Capacity.card (dual U) {e}
  rw [Set.ncard_singleton] at one
  have flat : Flat V Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (sub_hull V Set.univ)
  obtain ⟨C,cut,le⟩ := small V Set.univ
    (paddedExclusion n (dual U) {e} excluded.dual).1 flat (by omega)
  obtain ⟨lift,off⟩ := cut.unpin (Set.subset_univ _)
  have h := (circuitDual U C).mpr lift
  refine ⟨C,h,fun hit ↦ (off hit).2 rfl,(h.nullity_insert e).2,?_⟩
  exact (Nat.mul_le_mul_left k (h.overlap_insert e)).trans (le.trans (by omega))

end GroupOptimization.GeneralDeltaIP.Grid
