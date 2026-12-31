import GeneralDeltaChallenges.ShoreIndex
import GeneralDeltaIP.ShoreColumns.Results
import GroupOptimization.Minimization.Selection

namespace GroupOptimization.GeneralDeltaIP.Shore

open GroupSFM GroupSFM.Machine
open scoped Classical

theorem position : Position := by
  intro Ω E n S e x data key eq
  have ex (i) : ∃ a, x i ∈ S i a := by
    have h := (e i).symm_apply_apply (x i)
    rw [eq] at h
    rcases hx : e i (x i) with ⟨a,j⟩ | z
    · rw [hx] at h
      change label (S i) a j = x i at h
      exact ⟨a,h ▸ label_mem (S i) a j⟩
    exact z.elim
  let a := fun i ↦ pick (ex i)
  have code : SP E (fun i ↦ .idx (a i).val) := by
    refine data.len.selectIndex (R := fun i k ↦ x i ∈ S i k) ex fun _ l j ↦ ?_
    exact ((data.pull l).get (i := fun i ↦ i.2) j).mem (key.pull l)
  have sub : SP E (fun i ↦ .mask (S i (a i))) := data.get code
  have localEx (i) := label_surj (S i) (a i) (x i) (pick_spec (ex i))
  refine ⟨a,fun i ↦ pick (localEx i), ?_, code, ?_⟩
  · intro i
    apply (e i).symm.injective
    rw [Equiv.symm_apply_apply, eq]
    exact (pick_spec (localEx i)).symm
  have ids := sub.orderedIndices (r := fun i ↦ (S i (a i)).card) fun _ ↦ rfl
  refine sub.card.selectIndex (R := fun i k ↦ label (S i) (a i) k = x i)
    localEx fun _ l j ↦ ?_
  exact ((ids.pull l).get (i := fun i ↦ i.2) j).eqFin (key.pull l)

end GroupOptimization.GeneralDeltaIP.Shore
