import GeneralDeltaChallenges.GraphEndpoints

/-! # Binary realization with the last vertex grounded -/

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Actual Subdivision

private theorem single_diff {n : ℕ} (u v j : Fin (n+1)) :
    (Pi.single j 1 : Fin (n+1) → ZMod 2) v - (Pi.single j 1 : Fin (n+1) → ZMod 2) u =
      if u ≠ v ∧ (u = j ∨ v = j) then 1 else 0 := by
  by_cases loop : u = v
  · simp [loop]
  by_cases hu : u = j
  · have hv : v ≠ j := fun eq ↦ loop (hu.trans eq.symm)
    simp [hu,hv,hv.symm,CharTwo.neg_eq]
  by_cases hv : v = j <;> simp [hu,hv,loop]

private theorem grounded {n : ℕ} (x : Fin (n+1) → ZMod 2) :
    (fun i ↦ x i - x (Fin.last n)) =
      ∑ j : Fin n, (x j.castSucc - x (Fin.last n)) •
        (Pi.single j.castSucc 1 : Fin (n+1) → ZMod 2) := by
  have expand (y : Fin (n+1) → ZMod 2) :
      y = ∑ i, y i • (Pi.single i 1 : Fin (n+1) → ZMod 2) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [Fin.sum_univ_castSucc,sub_self,zero_smul,add_zero] using
    expand (fun i ↦ x i - x (Fin.last n))

theorem realization_of (h : Endpoints) : Realization := by
  intro m n A simple
  let d := diff (ZMod 2) (head A) (tail A)
  have col (j : Fin n) :
      (A.map (Int.castRingHom (ZMod 2))).col j = d (Pi.single j.castSucc 1) := by
    funext e
    change (A e j : ZMod 2) = (Pi.single j.castSucc 1 : Fin (n+1) → ZMod 2) (right (A e)) -
      (Pi.single j.castSucc 1 : Fin (n+1) → ZMod 2) (left (A e))
    rw [single_diff,h _ (simple e)]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨_,(col j).symm⟩
  rintro _ ⟨x,rfl⟩
  have shift : d x = d (fun i ↦ x i - x (Fin.last n)) := by
    funext e
    change x (tail A e) - x (head A e) =
      (x (tail A e) - x (Fin.last n)) - (x (head A e) - x (Fin.last n))
    abel
  change d x ∈ readings (ZMod 2) A
  rw [shift,grounded,map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [map_smul,← col]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

end GroupOptimization.GeneralDeltaIP.GraphGuide
