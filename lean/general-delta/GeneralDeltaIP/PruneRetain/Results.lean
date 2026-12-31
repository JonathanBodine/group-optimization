import GeneralDeltaChallenges.PrunePattern
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.Triangular.Regularity
import GeneralDeltaIP.WingCost.Basic

/-! # Restoring pinned labels and iterating triangular descent -/

namespace GroupOptimization.GeneralDeltaIP.Prune

open Relations Binary Triangular Function Replication Block
open scoped Classical

theorem returnPins : ReturnPins := by
  intro E M _ _ U V D T dis minor
  suffices HasMinor (project U (D ∪ T)) (project (center U D) T) from this.trans minor
  let P := (Subtype.val : ↥(D ∪ T) → E) ⁻¹' D
  let f : T → ↥(D ∪ T) := fun i ↦ ⟨i.val,.inr i.property⟩
  apply (Grid.readMinor _ _).mpr
  refine ⟨P,f,fun _ _ eq ↦ Subtype.ext (congrArg (Subtype.val : ↥(D ∪ T) → E) eq),
    fun i ↦ Set.disjoint_right.mp dis i.property,?_⟩
  ext x
  rw [Grid.mem_pinRead,mem_project]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,zero,rfl⟩
    exact ⟨y,Wing.mem_center_iff.mpr ⟨hy,fun i hi ↦ zero ⟨i,.inl hi⟩ hi⟩,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
  exact ⟨_,mem_project.mpr ⟨y,mem,rfl⟩,fun i hi ↦ zero i.val hi,rfl⟩

private theorem retained_read {E M I : Type} {U : Space E} {V : Space M}
    {l : I → E} (inj : Injective l) (reg : Regular (copies U l))
    (minor : HasMinor (copies U l) V) :
    ∃ S : Set E, Regular (project U S) ∧ HasMinor (project U S) V := by
  let e := Equiv.ofInjective l inj
  have eq : copies (project U (Set.range l)) e = copies U l := by
    rw [copies,project,← Submodule.map_comp]
    rfl
  rw [← eq] at reg minor
  refine ⟨Set.range l,?_,(Minor.refl.has.relabel e).trans minor⟩
  have back := Replication.regular e.symm reg
  rwa [copies_leftInverse _ e.apply_symm_apply] at back

theorem retention_of_step (step : StepDown) : Retention := by
  intro F _ R replicate thin k m
  induction k with
  | zero =>
    refine ⟨m,?_⟩
    intro E _ U bound minor
    have reg := tau_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    exact retained_read injective_id (by simpa using reg) (by simpa using minor)
  | succ k ih =>
    obtain ⟨j,prev⟩ := ih
    obtain ⟨i,right⟩ := thin j
    obtain ⟨l,left⟩ := thin i
    obtain ⟨n,many⟩ := replicate l
    refine ⟨n,?_⟩
    intro E _ U bound minor
    obtain ⟨S,hit,progress⟩ := step U _ _ _ (minor.trans many) left right
    have low : tau (project U S) ≤ k := by
      rcases progress with reg|less
      · rw [tau_eq_zero_iff.mpr reg]
        exact Nat.zero_le _
      omega
    obtain ⟨T,reg,found⟩ := prev (project U S) low hit
    let l : T → E := fun x ↦ x.val.val
    have inj : Injective l := Subtype.val_injective.comp Subtype.val_injective
    have eq : project (project U S) T = copies U l := by
      rw [project,project,← Submodule.map_comp]
      rfl
    rw [eq] at reg found
    exact retained_read inj reg found

end GroupOptimization.GeneralDeltaIP.Prune
