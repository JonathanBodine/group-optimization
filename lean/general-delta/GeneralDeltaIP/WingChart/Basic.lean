import GeneralDeltaChallenges.WingChart
import GeneralDeltaIP.BlockChoose.Results

/-! # Private charts and clearing a word

Each row is the private word for a unit input. Subtracting the private
rows with their prescribed coefficients leaves a word in the center.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary Block Finset
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

theorem Chart.of_private {J : Set ι} (inside : J ⊆ D) (h : Private U D J) :
    ∃ P : Chart U D, P.slots = J := by
  choose row words using fun i : ι ↦ (h (fun j ↦ if i = j then 1 else 0)).exists
  exact ⟨⟨J,inside,h,row,fun i _ ↦ (words i).1,fun i _ ↦ (words i).2.1,
    fun i _ j hj ↦ (words i).2.2 j ⟨inside hj,hj⟩⟩,rfl⟩

theorem chart_exists [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) :
    Nonempty (Chart U D) := by
  obtain ⟨J,inside,h⟩ := choose_eq U D
  obtain ⟨P,_⟩ := Chart.of_private inside h
  exact ⟨P⟩

theorem Chart.decompose [Fintype ι] (P : Chart U D) (x : ι → ZMod 2) (hx : x ∈ U) :
    ∃ y ∈ P.space, x = y + ∑ i ∈ P.slots.toFinset, x i • P.row i := by
  let z := ∑ i ∈ P.slots.toFinset, x i • P.row i
  have hz : z ∈ U := U.sum_mem fun i hi ↦ U.smul_mem _ (P.mem i (Set.mem_toFinset.mp hi))
  refine ⟨x - z,⟨U.sub_mem hx hz,LinearMap.mem_ker.mpr ?_⟩,(sub_add_cancel x z).symm⟩
  funext j
  change x j - z j = 0
  apply sub_eq_zero.mpr
  simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem j.val (Set.mem_toFinset.mpr j.property)]
  · simp [P.entry _ j.property _ j.property]
  intro i hi ne
  simp [P.entry i (Set.mem_toFinset.mp hi) _ j.property,ne]

end GroupOptimization.GeneralDeltaIP.Wing
