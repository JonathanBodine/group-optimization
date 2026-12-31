import GeneralDeltaIP.GroupFresh.Basic
import GeneralDeltaChallenges.RelationReduced

/-! # Elementary words off a section add exactly one direction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x : Bits (E ⊕ M)} {z : Bits M}

theorem live_support {U : Space I} {u : Bits I} (hu : u ∈ U) :
    support u ⊆ live U := fun _ hn ↦ ⟨u,hu,hn⟩

theorem in_section (sec : Section T L) (hx : x ∈ T) :
    x ∈ L ↔ (live L)ᶜ.indicator x = 0 := by
  constructor
  · intro hl
    funext j
    by_cases hj : j ∈ live L
    · exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj) _
    rw [Set.indicator_of_mem (Set.mem_compl hj)]
    exact by_contra fun nz ↦ hj ⟨x,hl,nz⟩
  intro h
  refine sec.of_support hx fun j hj ↦ by_contra fun n ↦ hj ?_
  exact (Set.indicator_of_mem (Set.mem_compl n) x).symm.trans (congrFun h j)

theorem exterior_step {y : Bits (E ⊕ M)} (sec : Section T L) (hy : y ∈ T)
    (el : Pair.Elementary (keep T (live L)ᶜ) ((live L)ᶜ.indicator y)) :
    OneMore T L y := by
  refine ⟨hy,fun h ↦ el.2.1 ((in_section sec hy).mp h), (live L ∪ support y)ᶜ,?_⟩
  ext z
  rw [mem_bump,mem_center_iff]
  constructor
  · rintro (hl|⟨u,hu,rfl⟩)
    · exact ⟨sec.le hl,fun j hj ↦ by_contra fun n ↦ hj (.inl ⟨z,hl,n⟩)⟩
    refine ⟨T.add_mem hy (sec.le hu),fun j hj ↦ ?_⟩
    have n : u j = 0 := by_contra fun h ↦ hj (.inl ⟨u,hu,h⟩)
    have m : y j = 0 := by_contra fun h ↦ hj (.inr h)
    rw [Pi.add_apply,n,m,add_zero]
  rintro ⟨hz,hz0⟩
  by_cases zero : (live L)ᶜ.indicator z = 0
  · exact .inl ((in_section sec hz).mpr zero)
  have sub : support ((live L)ᶜ.indicator z) ⊆ support ((live L)ᶜ.indicator y) := by
    intro j hj
    by_cases h : j ∈ (live L)ᶜ
    · simp only [mem_support,Set.indicator_of_mem h] at hj ⊢
      exact fun n ↦ hj (hz0 j (fun h' ↦ h'.elim h (fun he ↦ he n)))
    exact False.elim (hj (Set.indicator_of_notMem h _))
  have eq := bits_equal (Set.Subset.antisymm sub
    (el.2.2 _ (mem_keep_iff.mpr ⟨z,hz,rfl⟩) zero sub))
  refine .inr ⟨z-y,(in_section sec (T.sub_mem hz hy)).mpr ?_,by abel⟩
  funext i
  by_cases hi : i ∈ (live L)ᶜ
  · have e := congrFun eq i
    simp only [Set.indicator_of_mem hi] at e
    rw [Set.indicator_of_mem hi,Pi.sub_apply,e,sub_self,Pi.zero_apply]
  exact Set.indicator_of_notMem hi _

end GroupOptimization.GeneralDeltaIP.Relations
