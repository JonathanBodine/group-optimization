import GeneralDeltaChallenges.RelationSplit
import GeneralDeltaIP.PairGeneration.Results
import GeneralDeltaIP.Pair.Restrict

/-! # Elementary words meeting a carrier

Fix a carrying word x. If an elementary word y meets x and misses F,
decompose y - x into elementary words inside its support. Each summand
meets x by minimality of y. A summand missing F must also omit some
coordinate of y outside x, by minimality of x.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations.Splitting

open Function

variable {I : Type} {U : Space I} {F : Set I} {x y v : Bits I}

theorem equal {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) : a = b :=
  (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ ha hb

theorem meet (hy : Pair.Elementary U y) (hv : Pair.Elementary U v)
    (hit : (support x ∩ support y).Nonempty) (sub : support v ⊆ support (y-x)) :
    (support x ∩ support v).Nonempty := by
  by_contra miss
  have le : support v ⊆ support y := by
    intro i hi h
    have zero : x i = 0 := by_contra fun ne ↦ miss ⟨i,ne,hi⟩
    exact sub hi (sub_eq_zero.mpr (h.trans zero.symm))
  obtain ⟨i,hi,hj⟩ := hit
  exact miss ⟨i,hi,hy.2.2 v hv.1 hv.2.1 le hj⟩

theorem shorter (hx : x ∈ carrying U F) (hy : y ∈ U) (hv : v ∈ U)
    (hit : (support x ∩ support y).Nonempty) (sub : support v ⊆ support (y-x))
    (miss : ¬ (support y ∩ F).Nonempty) (miss' : ¬ (support v ∩ F).Nonempty) :
    support v \ support x ⊂ support y \ support x := by
  constructor
  · rintro i ⟨hi,off⟩
    have zero : x i = 0 := not_ne_iff.mp off
    exact ⟨fun h ↦ sub hi (sub_eq_zero.mpr (h.trans zero.symm)),off⟩
  intro le
  let w := y - x - v
  have sw : support w ⊆ support x := by
    intro i hi zero
    have eq : y i = v i := by
      by_cases ny : y i = 0
      · have zero' : v i = 0 := by_contra fun ne ↦
          sub ne (sub_eq_zero.mpr (ny.trans zero.symm))
        exact ny.trans zero'.symm
      exact equal ny (le ⟨ny,fun ne ↦ ne zero⟩).1
    exact hi (show y i - x i - v i = 0 by rw [zero,sub_zero,eq,sub_self])
  have nw : w ≠ 0 := by
    obtain ⟨j,hj,hF⟩ := hx.2
    have ny : y j = 0 := by_contra fun ne ↦ miss ⟨j,ne,hF⟩
    have nv : v j = 0 := by_contra fun ne ↦ miss' ⟨j,ne,hF⟩
    intro eq
    have h := congrFun eq j
    simp [w,ny,nv,show x j ≠ 0 from hj] at h
  obtain ⟨i,hi,hj⟩ := hit
  have same : y i - x i = 0 := sub_eq_zero.mpr (equal hj hi)
  have zero : v i = 0 := by_contra fun ne ↦ sub ne same
  exact hx.1.2.2 w (U.sub_mem (U.sub_mem hy hx.1.1) hv) nw sw hi
    (show y i - x i - v i = 0 by rw [same,zero,sub_zero])

theorem crossing [Fintype I] (hx : x ∈ carrying U F) (hy : Pair.Elementary U y)
    (hit : (support x ∩ support y).Nonempty) :
    y ∈ Submodule.span (ZMod 2) (carrying U F) := by
  induction y using WellFounded.induction
      (measure fun z : Bits I ↦ (support z \ support x).ncard).wf with
  | h y ih =>
    by_cases miss : (support y ∩ F).Nonempty
    · exact Submodule.subset_span ⟨hy,miss⟩
    let W := Submodule.span (ZMod 2) (carrying U F)
    have le : Pair.onSet U (support (y-x)) ≤ W := by
      refine (span_elementary _).trans (Submodule.span_le.mpr ?_)
      intro v hv
      have elem := Pair.elementary_of_onSet hv
      by_cases miss' : (support v ∩ F).Nonempty
      · exact Submodule.subset_span ⟨elem,miss'⟩
      have sub := (Pair.mem_onSet.mp hv.1).2
      exact ih v (Set.ncard_lt_ncard (shorter hx hy.1 elem.1 hit sub miss miss'))
        elem (meet hy elem hit sub)
    have mem : y - x ∈ W := le (Pair.mem_onSet.mpr ⟨U.sub_mem hy.1 hx.1.1,Set.Subset.rfl⟩)
    simpa only [sub_add_cancel] using W.add_mem mem (Submodule.subset_span hx)

end GroupOptimization.GeneralDeltaIP.Relations.Splitting
