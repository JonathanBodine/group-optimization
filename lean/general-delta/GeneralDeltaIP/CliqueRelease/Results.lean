import GeneralDeltaChallenges.CliqueRelease
import GeneralDeltaIP.CliqueSection.Basic

/-! # Releasing a private section at its non-root contact slots -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Function Relations Block
open scoped Classical

theorem release : Release := by
  intro E M _ _ _ k X S D f g r h rule gain
  choose! slot inside read using gain.slot
  let J := D \ slot '' {i ∈ contacts X f | i ≠ r}
  have off (i) (hi : i ∈ contacts X f) (ne : i ≠ r) : slot i ∉ J :=
    fun hx ↦ hx.2 ⟨i,⟨hi,ne⟩,rfl⟩
  refine ⟨J,slot,Set.sdiff_subset.trans gain.sub,?_,?_⟩
  · intro x hx sub
    have mem : x ∈ center X Dᶜ := Section.mem.mpr ⟨hx,sub.trans Set.sdiff_subset⟩
    have zero (i) (ne : i ≠ r) : f x i = 0 := by
      by_contra nz
      have hi : i ∈ contacts X f := ⟨f x,⟨x,hx,rfl⟩,nz⟩
      exact off i hi ne (sub (show x (slot i) ≠ 0 by rwa [read i hi x mem]))
    have root := rule.2.1 x hx
    rw [sum_eq_single_of_mem r (mem_univ _) (fun i _ ne ↦ zero i ne)] at root
    apply gain.faithful x mem
    funext i
    by_cases eq : i = r
    · exact eq.symm ▸ root
    exact zero i eq
  intro i hi ne
  have hit := rule.2.2 i hi ne
  rw [← gain.equal] at hit
  obtain ⟨x,hx,eq⟩ := hit
  refine ⟨gain.sub (inside i hi),off i hi ne,x,hx.1,?_,?_,eq,(gain.value x hx).trans
    (congrArg h eq)⟩
  · intro e he
    by_cases same : e = slot i
    · exact .inl same
    refine .inr ⟨(Section.mem.mp hx).2 he,?_⟩
    rintro ⟨j,⟨hj,jr⟩,rfl⟩
    have ji : j ≠ i := fun bad ↦ same (congrArg slot bad)
    apply he
    rw [read j hj x hx,eq]
    simp [pair,jr,ji]
  · rw [read i hi x hx,eq]
    simp [pair,ne]

end GroupOptimization.GeneralDeltaIP.Clique
