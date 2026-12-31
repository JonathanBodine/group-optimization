import GeneralDeltaChallenges.GridPattern
import GeneralDeltaIP.GridLast.Results
import GeneralDeltaIP.GridBad.Results
import GeneralDeltaIP.GridResponse.Results

/-! # Connected incidence patterns

A separation of the row types would split a strand into two nonempty
parts. On each row at most one part could contribute to the sum, so
that part would already be silent.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations
open scoped Classical

theorem badLimit : BadLimit := badLimit_of_laws responseLaws

theorem patternConnection : PatternConnection := by
  intro E _ U X Y P t f w z H W C tab rows c minimal A ss ne
  by_contra no
  let L := {e | ((H e ∩ z '' W) ∩ A).Nonempty}
  have contained (e : E) (he : e ∈ C) (hit : e ∈ L) : H e ∩ z '' W ⊆ A := by
    intro a ha
    by_contra out
    exact no ⟨_,⟨e,he,rfl⟩,hit,a,ha,out⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨_,⟨e,he,rfl⟩,inc⟩ := ss.1 ha
  have part : (C ∩ L).Nonempty := ⟨e,he,a,inc,ha⟩
  have strict : C ∩ L ⊂ C := by
    refine ⟨Set.inter_subset_left,fun sub ↦ ss.2 ?_⟩
    rintro b ⟨_,⟨i,hi,rfl⟩,mem⟩
    exact contained i hi (sub hi).2 mem
  apply minimal.2 _ strict part
  intro r hr
  have typ : z r ∈ z '' W := ⟨r,hr,rfl⟩
  have read (i : E) (hi : i ∈ C) (miss : z r ∉ H i) : w r i = 0 := by
    rw [tab.bit r (rows hr) i (Set.subset_sUnion_of_mem c hi)]
    exact ite_eq_right (fun h ↦ miss h.2)
  by_cases hit : z r ∈ A
  · refine (Last.restrict _ ?_).trans (minimal.1 r hr)
    exact fun i hi ↦ read i hi.1 fun mem ↦ hi.2 ⟨z r,⟨mem,typ⟩,hit⟩
  exact Last.vanish _ _ (fun i hi ↦ read i hi.1 fun mem ↦
    hit (contained i hi.1 hi.2 ⟨mem,typ⟩))

end GroupOptimization.GeneralDeltaIP.Grid
