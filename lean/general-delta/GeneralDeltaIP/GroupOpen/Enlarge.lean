import GeneralDeltaIP.GroupOpen.Results
import GeneralDeltaIP.GroupCut.Results
import GeneralDeltaIP.GroupAttach.Results
import GeneralDeltaIP.GroupReduce.Results

/-! # An enlargement of cost at most three times the number of groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem fullEnlarge : FullEnlarge := by
  intro E M I _ _ _ T L s r g C even faith mx _ grp all
  let choices := {p : Rel E M × (M → I) |
    Grouped T p.1 s r p.2 C ∧ active p.1 = Set.univ}
  obtain ⟨⟨H,f⟩,⟨gr,act⟩,minim⟩ := Set.exists_min_image choices
    (fun p ↦ (pureSet p.1 p.2).ncard) (Set.toFinite _) ⟨(L,g),grp,all⟩
  have minimal : MinimalPure T H s r f C :=
    fun H' f' h e ↦ minim (H',f') ⟨h,e⟩
  have sep := pureCut T H s r f C even mx gr act faith minimal
  obtain ⟨P,_,gen,bound⟩ := opening T H s r f C even mx gr act
  rw [show 3*r = 2*r+r by omega]
  exact attach T (opened T P) (pureSet H f) (2*r) r le_sup_left sep gen
    (fun S dis ↦ (Nat.le_add_right _ _).trans (bound S dis))

theorem activeEnlarge : ActiveEnlarge := dropInactive fullEnlarge

theorem faithfulEnlarge : FaithfulEnlarge := activeReduction activeEnlarge

theorem enlarge : Enlarge := addCopies faithfulEnlarge

end GroupOptimization.GeneralDeltaIP.Relations
