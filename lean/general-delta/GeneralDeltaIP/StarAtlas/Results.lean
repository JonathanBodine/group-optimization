import GeneralDeltaChallenges.StarAtlas
import GeneralDeltaIP.StarLocal.Results
import GeneralDeltaIP.StarRepeat.Results

/-! # Lifting signed stars on each trial domain -/

namespace GroupOptimization.GeneralDeltaIP.StarRepair

open Finset Binary Cap Saturation Subdivision Module
open scoped Classical

variable {E V : Type}

private theorem tension_on (a z : E → V) (Y : Set E) :
    project (tension (ZMod 2) a z) Y =
      tension (ZMod 2) (a ∘ (Subtype.val : Y → E)) (z ∘ Subtype.val) := by
  rw [project,tension,← LinearMap.range_comp]
  rfl

private theorem generated_on (M : V → E → ℚ) (Y : Set E) :
    project (generated M) Y = generated (fun v (e : Y) ↦ M v e.val) := by
  rw [project,generated,Submodule.map_span,← Set.range_comp]
  rfl

private theorem extend (a z : E → V) (Y : Set E) (S : Finset V) (m : V → Y → ℚ)
    (signs : Marked (a ∘ (Subtype.val : Y → E)) (z ∘ Subtype.val) S m) :
    ∃ M, Marked a z S M ∧ project (generated M) Y = generated m := by
  let M (v : V) (e : E) : ℚ := if h : e ∈ Y then m v ⟨e,h⟩
    else if v ∉ S ∧ e ∈ star a z v then 1 else 0
  have eq (v) (e : Y) : M v e.val = m v e := by simp [M,e.property]
  refine ⟨M,?_,?_⟩
  · intro v e
    by_cases h : e ∈ Y
    · rw [show M v e = m v ⟨e,h⟩ from eq v ⟨e,h⟩]
      exact signs v ⟨e,h⟩
    simp only [M,dite_eq_right h]
    split <;> simp
  rw [generated_on]
  exact congrArg generated (funext fun v ↦ funext (eq v))

theorem localAtlas : Local := by
  intro E V _ _ D k a z L cap close h
  obtain ⟨A,trials⟩ := repeatTrials L _ cap close (star a z) h
  have localLift (i : Fin h) :
      ∃ M, Marked a z (removed A) M ∧ project (generated M) (domain (star a z) (A i)) ≤
        project L (domain (star a z) (A i)) := by
    let Y := domain (star a z) (A i)
    let l := a ∘ (Subtype.val : Y → E)
    let r := z ∘ (Subtype.val : Y → E)
    have pass (v) (hv : v ∉ removed A) :
        clean (project L Y) (tension (ZMod 2) l r) (star l r v) := by
      have test := trials.pass i v hv
      rw [tension_on] at test
      exact test
    obtain ⟨m,signs,sub⟩ := stars l r _ _ pass
    obtain ⟨M,good,eq⟩ := extend a z Y _ m signs
    exact ⟨M,good,eq.trans_le sub⟩
  choose M good sub using localLift
  refine ⟨A,M,trials.apart,trials.small,?_,good,sub⟩
  simpa only [removed,card_univ,Fintype.card_fin] using
    card_biUnion_le_card_mul univ A _ (fun i _ ↦ trials.small i)

theorem near_of (rank : BinarySpan) : Near := by
  intro E V _ _ D k a z L cap close S M signs Y sub
  have loss := rank_loss_le_log_of_atMost (rho_le_iff.mp cap) Y
  have cmp := (distance_project_le _ _ Y).trans close
  have dim := finrank_le_finrank_add_distance (project (modTwo L) Y)
    (project (tension (ZMod 2) a z) Y)
  have marked : Marked (a ∘ (Subtype.val : Y → E)) (z ∘ Subtype.val) S
      (fun v (e : Y) ↦ M v e.val) := fun v e ↦ signs v e.val
  have bound := (rank _ _ _ _ marked).2
  rw [← generated_on,← tension_on] at bound
  change finrank (ZMod 2) (project (tension (ZMod 2) a z) Y) ≤
    finrank ℚ (project (generated M) Y) + S.card at bound
  rw [distance_comm,distance_of_le sub]
  omega

end GroupOptimization.GeneralDeltaIP.StarRepair
