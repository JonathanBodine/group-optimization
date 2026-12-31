import GeneralDeltaChallenges.DeviceTurns
import GeneralDeltaIP.SparseRepair.Basic

/-! # Enforcing the triple equations on a closest regular comparison -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Binary

theorem correctParity : CorrectParity := by
  classical
  intro E C _ V r J ev
  let coord (e : E) : Bits E →ₗ[ZMod 2] ZMod 2 := LinearMap.proj e
  let test (i : C) := coord (r i 0) + coord (r i 1) + coord (r i 2)
  have tests : ∀ f ∈ test '' (J : Set C), SparseEquation 3 f ∧ V ≤ LinearMap.ker f := by
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨⟨Finset.univ.image (r i),?_,?_⟩,fun x hx ↦ LinearMap.mem_ker.mpr (ev i hi x hx)⟩
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := r i))
    intro x zero
    have hz (j) : x (r i j) = 0 := zero _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    change parity (r i) x = 0
    simp [parity,hz]
  obtain ⟨R,reg,dist⟩ := exists_closest V
  obtain ⟨S,_,regular,_,ker,left,right⟩ := sparseRepair V R 3 _ reg tests
  refine ⟨pin R S,regular,?_,?_⟩
  · intro i hi x hx
    exact LinearMap.mem_ker.mp (ker (test i) ⟨i,hi,rfl⟩ hx)
  rw [← dist,distance_eq_max_deficit,distance_eq_max_deficit]
  omega

end GroupOptimization.GeneralDeltaIP.Device
