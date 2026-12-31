import GeneralDeltaChallenges.StarMachine
import GeneralDeltaIP.StarTrialCode.Results

/-! # Add the first unsuccessful vertex, leaving a finished set unchanged -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {B T : ∀ i, Finset (Fin (m i))} {e : ∀ i, Fin (N i)}

theorem step_mem {m : ℕ} (T F : Finset (Fin m)) (v : Fin m) :
    (v ∈ T ∨ v ∈ F ∧ ∀ w, w ∈ F → v ≤ w) ↔ v ∈ step T F := by
  unfold step
  split
  · next h =>
    rw [mem_insert]
    constructor
    · rintro (old|⟨fail,least⟩)
      · exact Or.inr old
      exact Or.inl (le_antisymm (least _ (F.min'_mem h)) (F.min'_le v fail))
    rintro (rfl|old)
    · exact Or.inr ⟨F.min'_mem h,fun w hw ↦ F.min'_le w hw⟩
    exact Or.inl old
  next h =>
    simp [not_nonempty_iff_eq_empty.mp h]

theorem stepCode (mask : SP E (fun i ↦ .mask (T i)))
    (fail : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ .mask (step (T i) (B i))) := by
  refine mask.len.mask fun _ l v ↦ ?_
  have least := (mask.len.pull l).all (R := fun (i : Machine.Steps m) w ↦ w ∈ B i.1 → i.2 ≤ w) ?_
  · have add := ((fail.pull l).mem v).conj least
    exact (((mask.pull l).mem v).disj add).iff fun i ↦ step_mem (T i.1) (B i.1) i.2
  intro _ k w
  exact (((fail.pull (k.trans l)).mem w).imp ((v.pull k).le w)).iff fun _ ↦ Iff.rfl

theorem unionCode (mask : SP E (fun i ↦ .mask (T i)))
    (other : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ .mask (T i ∪ B i)) := by
  refine mask.len.mask fun _ l v ↦ ?_
  exact (((mask.pull l).mem v).disj ((other.pull l).mem v)).iff fun _ ↦ mem_union.symm

end GroupOptimization.GeneralDeltaIP.StarCode
