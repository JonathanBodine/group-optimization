import GeneralDeltaChallenges.GridBundle
import GeneralDeltaIP.MarkDualPanel.Results

/-! # Adding dependencies and pinning labels -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T : Set E}

theorem Dep.word (s : Dep U S) : ∃ x ∈ dual U, ∀ i, x i ≠ 0 ↔ i ∈ S := by
  obtain ⟨x,hx,rfl⟩ := s
  exact ⟨x,hx,fun i ↦ ⟨fun nz ↦ ⟨Set.mem_univ _,nz⟩,fun h ↦ h.2⟩⟩

theorem Dep.empty (U : Space E) : Dep U ∅ :=
  ⟨0,(dual U).zero_mem,by ext; simp [activeOn]⟩

theorem Dep.symmDiff (s : Dep U S) (t : Dep U T) : Dep U ((S \ T) ∪ (T \ S)) := by
  obtain ⟨x,hx,ex⟩ := s.word
  obtain ⟨y,hy,ey⟩ := t.word
  refine ⟨x+y,(dual U).add_mem hx hy,?_⟩
  ext i
  simp only [activeOn,Set.mem_ofPred_eq,Set.mem_univ,true_and,Pi.add_apply,
    Set.mem_union,Set.mem_sdiff,← ex,← ey]
  exact (by decide : ∀ a b : ZMod 2, a+b ≠ 0 ↔
    (a ≠ 0 ∧ ¬ b ≠ 0) ∨ (b ≠ 0 ∧ ¬ a ≠ 0)) _ _

theorem Dep.add (s : Dep U S) (t : Dep U T) (dis : Disjoint S T) : Dep U (S ∪ T) := by
  have l : S \ T = S := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp dis hi⟩
  have r : T \ S = T := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp dis.symm hi⟩
  simpa only [l,r] using s.symmDiff t

theorem Dep.sdiff (s : Dep U S) (t : Dep U T) (sub : T ⊆ S) : Dep U (S \ T) := by
  simpa only [Set.sdiff_eq_empty.mpr sub,Set.union_empty] using s.symmDiff t

theorem Dep.pin (s : Dep U S) (T : Set E) : Dep (center U T) (S \ T) := by
  obtain ⟨x,hx,ex⟩ := s.word
  refine ⟨Tᶜ.indicator x,PanelDuality.dual_center.mpr ⟨x,hx,fun i hi ↦
    (Set.indicator_of_mem (Set.mem_compl hi) x).symm⟩,?_⟩
  ext i
  by_cases hit : i ∈ T <;> simp [activeOn,hit,ex]

theorem Dep.unpin (s : Dep (center U T) S) (dis : Disjoint S T) :
    ∃ D ⊆ T, Dep U (S ∪ D) := by
  obtain ⟨x,hx,ex⟩ := s.word
  obtain ⟨y,hy,same⟩ := PanelDuality.dual_center.mp hx
  refine ⟨T ∩ activeOn Set.univ y,Set.inter_subset_left,y,hy,?_⟩
  ext i
  by_cases hit : i ∈ T
  · have miss : i ∉ S := fun hi ↦ Set.disjoint_left.mp dis hi hit
    simp [miss,hit]
  simp [activeOn,hit,same i hit,ex]

end GroupOptimization.GeneralDeltaIP.Grid
