import GeneralDeltaChallenges.CrossLinks

/-! # Consistent orientation at every shared endpoint -/

namespace GroupOptimization.GeneralDeltaIP.Cross

open Timed

private theorem bitOrder (rd : Read) {R C S T : Type} {P : Pattern R C S T}
    (ord : ordered P) {i : R} {j : C} (live : spatial P i j) (b : Bool) (u v : ℤ)
    (cmp : (reading P.inner i j b ≠ P.upper i j → v < u) ∧
      (reading P.inner i j b ≠ P.lower i j → u < v)) :
    u < v ↔ b = firstBit P i j := by
  obtain ⟨ne, read⟩ := (rd P ord i j).2 live
  rw [read] at cmp
  split at cmp
  · next eq => exact iff_of_true (cmp.2 ne) eq
  · next diff => exact iff_of_false (cmp.1 (Ne.symm ne)).not_gt diff

theorem orientationOf (rd : Cross.Read) : Cross.Orientation := by
  intro R C S T P ord
  constructor
  · intro i j k ij ik
    obtain ⟨u,v,cmp⟩ := ord (fun _ : Bool ↦ i) (fun b : Bool ↦ if b then k else j)
      (fun b ↦ if b then 2 else 0) (fun _ ↦ 1)
    have a := bitOrder rd ord ij false (u false) (v false) (cmp false false)
    have b := bitOrder rd ord ij true (u true) (v false) (cmp true false)
    have c := bitOrder rd ord ik false (u false) (v true) (cmp false true)
    have d := bitOrder rd ord ik true (u true) (v true) (cmp true true)
    cases hj : firstBit P i j <;> cases hk : firstBit P i k <;>
      simp [hj,hk] at a b c d ⊢ <;> omega
  · intro i k j ij kj
    obtain ⟨u,v,cmp⟩ := ord (fun b : Bool ↦ if b then k else i) (fun _ : Bool ↦ j)
      (fun _ ↦ 1) (fun b ↦ if b then 2 else 0)
    have a := bitOrder rd ord ij true (u false) (v false) (cmp false false)
    have b := bitOrder rd ord ij false (u false) (v true) (cmp false true)
    have c := bitOrder rd ord kj true (u true) (v false) (cmp true false)
    have d := bitOrder rd ord kj false (u true) (v true) (cmp true true)
    cases hi : firstBit P i j <;> cases hk : firstBit P k j <;>
      simp [hi,hk] at a b c d ⊢ <;> omega

end GroupOptimization.GeneralDeltaIP.Cross
