import GeneralDeltaChallenges.AstraRegularParcels
import GeneralDeltaIP.GroupStable.Results
import GeneralDeltaIP.GroupFresh.Extension

/-! # Transferring a type detected on an exterior elementary vector -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Parcels

open Binary Relations Block Clique Function Module
open scoped Classical

open Wing

theorem move : Move := by
  intro E M I _ _ _ T L s r g C y d i F even mx grp all hy elem lit hit V
  have more := exterior_step grp.sectioned hy elem
  obtain ⟨x,hx,old,a,ha,b,hb,p⟩ := partner T L s r g C y d i F even mx grp all more lit hit
  obtain ⟨next,full⟩ := regroup T L s r g C y d i F grp all more lit hit x hx old a ha b hb p
  have up := update T L s r g C y d i F even mx grp all more lit hit (g b) next full
  refine ⟨g b,?_,next,full,?_,?_,up,?_⟩
  · have eq : codeMap E g x = pair i (g b) := by
      change collapse g (marks E M x) = _
      rw [p,collapse_pair,show g a = i from lit.1.2.1 ha]
    rw [← eq]
    obtain ⟨w,hw,rfl⟩ := (mem_bump.mp hx.1).resolve_left old
    rw [map_add,sub_add_eq_sub_sub,sub_self,zero_sub]
    exact C.neg_mem (grp.code hw)
  · have eq : bump L y = center T (live L ∪ support y)ᶜ := by
      obtain ⟨P,hP⟩ := more.2.2
      apply le_antisymm
      · intro z hz
        have ht : z ∈ T := (mem_center_iff.mp (show z ∈ center T P from hP ▸ hz)).1
        refine mem_center_iff.mpr ⟨ht,fun j hj ↦ ?_⟩
        rcases mem_bump.mp hz with old|⟨w,hw,rfl⟩
        · exact by_contra fun n ↦ hj (.inl ⟨z,old,n⟩)
        have o : w j = 0 := by_contra fun n ↦ hj (.inl ⟨w,hw,n⟩)
        have v : y j = 0 := by_contra fun n ↦ hj (.inr n)
        rw [Pi.add_apply,o,v,add_zero]
      intro z hz
      obtain ⟨ht,zero⟩ := mem_center_iff.mp hz
      rw [hP]
      refine mem_center_iff.mpr ⟨ht,fun j hj ↦ zero j ?_⟩
      have pin (w) (hw : w ∈ bump L y) : w j = 0 :=
        (mem_center_iff.mp (hP ▸ hw)).2 _ hj
      rintro (⟨w,hw,n⟩|n)
      · exact n (pin w (mem_bump.mpr (.inl hw)))
      exact n (pin y (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    unfold V pivot
    rw [eq]
    ext z
    simp only [mem_center_iff,Set.mem_singleton_iff,Set.mem_insert_iff,forall_eq,or_imp,
      forall_and]
    tauto
  · intro e zero z hz
    have e0 (w : Bits (E ⊕ M)) : residual e ∅ w = w (.inl e) := by
      rw [residual_apply,parity_empty,add_zero]
    simpa only [e0] using pivot_residual lit.2 hit (Stabilizing.blank (g := g) zero).1 hz
  intro e he
  have exclude (G) (typed : Typed L g e G) (ne : G ≠ fiber g i \ F) : False :=
    Typed.not_pure next full (up e G typed ne) he
  rcases readLaws T L s r g C e even mx grp all with pure|⟨k,G,hg⟩
  · left
    refine ⟨pure,fun old ↦ exclude ∅ (Stabilizing.blank old) ?_⟩
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp lit.1.2.2
    exact (Set.nonempty_iff_ne_empty.mp (show (fiber g i \ F).Nonempty from ⟨a,ha,out⟩)).symm
  right
  have eq : G = fiber g i \ F := by_contra (exclude G ⟨hg.2,.inr ⟨k,hg.1⟩⟩)
  subst G
  obtain ⟨a,ha⟩ := hg.1.1
  have ki : k = i := (show g a = k from hg.1.2.1 ha).symm.trans ha.1
  exact ki ▸ hg

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Parcels
