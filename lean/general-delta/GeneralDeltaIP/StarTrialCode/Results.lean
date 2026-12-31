import GeneralDeltaChallenges.StarTrial
import GeneralDeltaIP.StarDualTest.Results
import GeneralDeltaIP.StarTestCode.Results

/-! # Computing a star trial and checking it on the retained labels -/

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Matrix GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r N : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {Y S : ∀ i, Set (Fin (N i))} {e f : ∀ i, Fin (N i)}

private theorem diffCode (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (support : SP E (fun i ↦ .mask (S i).toFinset))
    (left : SP E (fun i ↦ .idx (e i).val)) (right : SP E (fun i ↦ .idx (f i).val))
    (b : Bool) : SP E (fun i ↦ .bit (decide (test (H i) (Y i \ S i) (e i) (f i) b))) := by
  refine testCode (Y := fun i ↦ Y i \ S i) testSpan data ?_ left right b
  refine mask.len.mask fun _ l j ↦ ?_
  exact (((mask.pull l).mem j).conj ((support.pull l).mem j).neg).iff fun i ↦ by simp

private theorem partnerCode (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (support : SP E (fun i ↦ .mask (S i).toFinset))
    (left : SP E (fun i ↦ .idx (e i).val)) (right : SP E (fun i ↦ .idx (f i).val)) :
    SP E (fun i ↦ .bit (decide (partner (H i) (Y i) (S i) (e i) (f i)))) := by
  have check := diffCode data mask support left right
  have both := (check false).disj (check true)
  refine ((mask.mem right).conj ((support.mem right).conj both)).iff fun i ↦ ?_
  rw [Set.mem_toFinset,Set.mem_toFinset]
  rfl

private theorem positiveCode (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (support : SP E (fun i ↦ .mask (S i).toFinset))
    (left : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (positive (H i) (Y i) (S i) (e i)))) := by
  refine (mask.len.any (R := fun i f ↦ partner (H i) (Y i) (S i) (e i) f ∧
    (∀ j, partner (H i) (Y i) (S i) (e i) j → f ≤ j) ∧
    test (H i) (Y i \ S i) (e i) f false) ?_).iff fun _ ↦ Iff.rfl
  intro _ l f
  have hit := partnerCode (data.pull l) (mask.pull l) (support.pull l)
    (left.pull l) f
  have pos := diffCode (data.pull l) (mask.pull l) (support.pull l) (left.pull l) f false
  have first := (mask.len.pull l).all (R := fun i j ↦ partner (H i.1) (Y i.1) (S i.1)
    (e i.1) j → i.2 ≤ j) ?_
  · exact (hit.conj (first.conj pos)).iff fun _ ↦ Iff.rfl
  intro _ k j
  have prev := partnerCode (data.pull (k.trans l)) (mask.pull (k.trans l))
    (support.pull (k.trans l)) (left.pull (k.trans l)) j
  exact (prev.imp ((f.pull k).le j)).iff fun _ ↦ Iff.rfl

theorem trialCode (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (support : SP E (fun i ↦ .mask (S i).toFinset)) :
    SP E (fun i ↦ .rats (trial (H i) (Y i) (S i))) := by
  refine mask.len.vector fun F l e ↦ ?_
  have pos := positiveCode (data.pull l) (mask.pull l) (support.pull l) e
  have sign := pos.ite (Run.oneQ F) (Run.oneQ F).negQ
  refine (((support.pull l).mem e).ite sign (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ S i.1 <;> simp [trial,h]
  split <;> simp [*]

theorem acceptsCode (data : SP E (fun i ↦ .integerMatrix (H i)))
    (mask : SP E (fun i ↦ .mask (Y i).toFinset))
    (support : SP E (fun i ↦ .mask (S i).toFinset)) :
    SP E (fun i ↦ .bit (decide (accepts (H i) (Y i) (S i)))) :=
  projectionCode checkProjection data mask (trialCode data mask support)

end GroupOptimization.GeneralDeltaIP.StarCode
