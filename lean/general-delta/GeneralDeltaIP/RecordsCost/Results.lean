import GeneralDeltaChallenges.RecordsGap
import GeneralDeltaIP.CyclicSparse.Results
import GeneralDeltaIP.CyclicOrder.Results
import GeneralDeltaIP.SquareTestFaces.Results
import GeneralDeltaIP.PrefixExtra.Results

/-! # Passing from side gaps to all cyclic differences -/

namespace GroupOptimization.GeneralDeltaIP.Records

open Function PairRepair SquareTest CyclicTest

private theorem nextTip {n : ℕ} (g : Gap n) :
    after (4*n+3) (tip g false) = tip g true := by
  have eq : (tip g true).val = (tip g false).val + 1 := by
    simp [tip,(rimLabels.2 _ _).2.2,Nat.add_assoc]
  have bound : (tip g true).val < 4*n+3+1 := (tip g true).isLt
  let i : Fin (4*n+3) := ⟨(tip g false).val,by omega⟩
  have first : tip g false = i.castSucc := Fin.ext rfl
  have second : tip g true = i.succ := Fin.ext eq
  rw [first,second,after,Fin.lastCases_castSucc]

theorem gapCost : GapCost := by
  intro n k J _ P cheap
  let p : Gap n → Rim n := fun g ↦ tip g true
  let B := Set.range (fun a : Fin 4 ↦ slot a (0 : Fin (n+1)))
  have count : B.ncard ≤ 4 := by
    rw [show B = (fun a : Fin 4 ↦ slot a (0 : Fin (n+1))) '' Set.univ from
      Set.image_univ.symm]
    exact le_trans Set.ncard_image_le (by simp [Set.ncard_univ])
  have inj : Injective p := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have pair : (a,i.succ) = (b,j.succ) := finProdFinEquiv.injective eq
    simpa using pair
  have cover : Bᶜ ⊆ Set.range p := by
    intro i hi
    obtain ⟨⟨a,t⟩,rfl⟩ := finProdFinEquiv.surjective i
    cases t using Fin.cases with
    | zero => exact (hi ⟨a,rfl⟩).elim
    | succ j => exact ⟨(a,j),rfl⟩
  have read (j : J) (g : Gap n) (_ : p g ∈ Bᶜ) :
      diff P j g = (derivative (4*n+3) ∘ P) j (p g) := by
    have test := (cyclicReading (4*n+3)).2.2 (P j) (tip g false)
    rw [nextTip] at test
    exact (add_comm _ _).trans test.symm
  obtain ⟨V,rank,close⟩ := PrefixTest.extra _ B k
    (pullCost _ Bᶜ (diff P) p k inj cover read cheap)
  exact ⟨V,rank.trans (Nat.add_le_add_left count k),close⟩

end GroupOptimization.GeneralDeltaIP.Records
