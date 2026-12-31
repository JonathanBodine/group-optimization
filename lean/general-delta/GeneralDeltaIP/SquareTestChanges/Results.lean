import GeneralDeltaChallenges.SquareTestSpokes
import GeneralDeltaIP.SquareTestFaces.Results
import GeneralDeltaIP.CyclicOrder.Results

/-! # Adjacent differences along the first side of the square -/

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Function Relations PairRepair CyclicTest

private theorem firstVal {n : ℕ} (i : Fin (n+1)) : (slot 0 i).val = i.val := by
  simp [(rimLabels.2 0 i).2.2]

private theorem atFirst {n : ℕ} (x : Bits (Rim n)) (i : Fin n) :
    PrefixTest.adjacent n (x ∘ slot 0) i = derivative (4*n+3) x (slot 0 i.succ) := by
  let j : Fin (4*n+3) := ⟨i.val, by omega⟩
  have left : slot 0 i.castSucc = j.castSucc := Fin.ext (firstVal _)
  have right : slot 0 i.succ = j.succ := Fin.ext (firstVal _)
  have step : after (4*n+3) (slot 0 i.castSucc) = slot 0 i.succ := by
    rw [left,right,after,Fin.lastCases_castSucc]
  have read := (cyclicReading (4*n+3)).2.2 x (slot 0 i.castSucc)
  rw [step] at read
  exact (add_comm _ _).trans read.symm

theorem topChangesOf (pres : PrefixTest.WithPrefixes) : TopChanges := by
  intro n k J _ P all good
  rcases good with ⟨V,rank,close⟩ | lam
  · let p : Fin n → Rim n := fun i ↦ slot 0 i.succ
    have inj : Injective p := by
      intro i j eq
      have vals := congrArg Fin.val eq
      apply Fin.ext
      simpa [p,firstVal] using vals
    refine ⟨V.map (readCols p), (Submodule.finrank_map_le _ _).trans
      (rank.trans (Nat.le_add_right _ _)), ?_⟩
    intro a ha
    obtain ⟨v, hv, small⟩ := close a ha
    refine ⟨readCols p v, Submodule.mem_map_of_mem hv, ?_⟩
    unfold wt
    rw [← Set.ncard_image_of_injective _ inj]
    refine le_trans (Set.ncard_le_ncard ?_) small
    rintro _ ⟨i,hit,rfl⟩
    change PrefixTest.adjacent n (P a ∘ slot 0) i - v (p i) ≠ 0 at hit
    rw [atFirst] at hit
    exact hit
  · exact pres P (slot 0) all lam

end GroupOptimization.GeneralDeltaIP.SquareTest
