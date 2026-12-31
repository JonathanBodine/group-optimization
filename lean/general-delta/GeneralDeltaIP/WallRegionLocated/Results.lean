import GeneralDeltaChallenges.WallRegionSites
import GeneralDeltaIP.WallRegionPanel.Results
import GeneralDeltaIP.WallRegionLocal.Results
import GeneralDeltaIP.WallRegionShared.Results

/-! # Sites occupied by a single physical or step label -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks Wall Subdivision
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t}

private theorem group_single (e : P.Labels) (j : Link (12*t)) :
    j ∈ P.groups {e} ↔ ∃ i : Steps P.lengths, i.1 = j ∧ P.steps i = e := by
  constructor
  · rintro ⟨x,⟨i,hi,rfl⟩,hx⟩
    exact ⟨i,hi,hx⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,⟨i,hi,rfl⟩,rfl⟩

private theorem phys_single (e : P.Labels) (i : P.F) :
    i ∈ P.physical {e} ↔ e.val = .inl i := by
  simp [Panel.physical,eq_comm]

theorem stepSites : StepSites := by
  intro a m t P e
  have groups : P.groups {P.steps e} = {e.1} := by
    ext j
    rw [group_single]
    constructor
    · rintro ⟨i,hi,eq⟩
      obtain rfl := (exactSteps a m t P).1 eq
      exact hi.symm
    intro hj
    exact ⟨e,(show j = e.1 from hj).symm,rfl⟩
  have none : P.points {P.steps e} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨i,hi,_⟩
    exact Sum.inr_ne_inl ((phys_single _ _).mp hi)
  simp [Panel.loc,Panel.sites,Panel.blocked,exceptions,groups,none]
  exact Set.pair_comm _ _

theorem physicalSites : PhysicalSites := by
  intro a m t P e i eq
  have groups : P.groups {e} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨k,_,rfl⟩ := (group_single e j).mp hj
    exact Sum.inr_ne_inl eq
  simp only [Panel.loc,Panel.sites,Panel.blocked,exceptions,groups,Set.image_empty,
    Set.union_empty]
  ext u
  simp [Panel.points,phys_single,eq]

private theorem physical_located (e : P.Labels) (i : P.F) (eq : e.val = .inl i) :
    (P.loc e).Nonempty ∧ P.loc e ⊆ Set.range P.p ∧
    ∀ v ∈ P.loc e, ∀ w ∈ P.loc e, far (a+1) v w := by
  have used := physical_used ((phys_single e i).mpr eq)
  have localize := locality a m t P _ used
  rw [physicalSites a m t P e i eq]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨u,hu,v,own,hit⟩ := used
    refine ⟨u,v,?_,own,hit⟩
    rintro rfl
    exact P.outside ((show P.o = u from own).symm ▸ hu)
  · rintro _ ⟨v,ne,rfl,hit⟩
    obtain ⟨w,rfl⟩ := (localize v ne hit).1
    exact ⟨_,(P.shift.owner_node P.D w).symm⟩
  rintro _ ⟨v,nv,rfl,hv⟩ _ ⟨w,nw,rfl,hw⟩
  have near := (localize v nv hv).2 w nw hw
  unfold far within close at near ⊢
  omega

theorem located : Located := by
  intro a m t P e
  rcases e.property with ⟨i,_,eq⟩|⟨_,⟨k,rfl⟩,eq⟩
  · exact physical_located e i eq.symm
  change Steps P.lengths at k
  have same : P.steps k = e := Subtype.ext eq
  rw [← same,stepSites a m t P k]
  refine ⟨⟨_,Set.mem_insert ..⟩,?_,?_⟩
  · rintro _ (rfl|h)
    · exact Set.mem_range_self _
    exact ⟨_,(Set.mem_singleton_iff.mp h).symm⟩
  have near := (wallSteps _ _ _).mp ⟨k.1,rfl,rfl⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro _ (rfl|rfl) _ (rfl|rfl) <;>
    simp only [far,within,close,P.shift.column,P.shift.level] <;> omega

end GroupOptimization.GeneralDeltaIP.WallRegion
