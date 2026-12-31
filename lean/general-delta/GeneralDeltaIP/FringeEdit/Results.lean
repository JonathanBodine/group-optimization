import GeneralDeltaChallenges.FringeEdit
import GeneralDeltaIP.GroupLaws.Bump
import GeneralDeltaIP.Binary.Projection

/-! # Protecting a shore by adjoining one supported word -/

namespace GroupOptimization.GeneralDeltaIP.Fringe

open Binary Module Relations
open scoped Classical

theorem edit : Edit := by
  intro E _ U S B sub test
  by_cases done : Protected U S B
  · exact ⟨U,le_rfl,by simp,rfl,done⟩
  unfold Protected at done
  push Not at done
  obtain ⟨x,hx,zero,bad⟩ := done
  let Z := bump U (S.indicator x)
  have inc : U ≤ Z := le_sup_left
  have added : S.indicator x ∈ Z := bump_mem _ _
  have split (v w : Bits E) : S.indicator (v + w) = S.indicator v + S.indicator w :=
    Set.indicator_add S v w
  have masked (y) (hy : y ∈ U) (hz : ∀ j ∈ B, y j = 0) : S.indicator y ∈ Z := by
    rcases (test x hx y hy zero hz).resolve_left bad with mem | mem
    · exact inc mem
    rw [split] at mem
    simpa only [add_sub_cancel_left] using Z.sub_mem (inc mem) added
  refine ⟨Z,inc,?_,?_,?_⟩
  · have nz : S.indicator x ≠ 0 := fun eq ↦ bad (eq.symm ▸ U.zero_mem)
    have rank := Submodule.finrank_sup_add_finrank_inf_eq U
      (Submodule.span (ZMod 2) {S.indicator x})
    rw [finrank_span_singleton nz] at rank
    rw [distance_of_le inc]
    unfold Z bump
    omega
  · refine le_antisymm ?_ (project_mono inc S)
    rintro _ ⟨y,hy,rfl⟩
    rcases mem_bump.mp hy with mem | ⟨w,hw,rfl⟩
    · exact ⟨y,mem,rfl⟩
    refine mem_project.mpr ⟨x + w,U.add_mem hx hw,?_⟩
    funext i
    simp [i.property]
  intro y hy hz
  rcases mem_bump.mp hy with mem | ⟨w,hw,rfl⟩
  · exact masked y mem hz
  have zeroW : ∀ j ∈ B, w j = 0 := by
    intro j hj
    simpa [sub hj,zero j hj] using hz j hj
  have twice : S.indicator (S.indicator x) = S.indicator x := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [split,twice]
  exact Z.add_mem added (masked w hw zeroW)

end GroupOptimization.GeneralDeltaIP.Fringe
