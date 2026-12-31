import GeneralDeltaChallenges.TablePool

/-! # Tagging disjoint blocks and their common complement -/

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Finset

theorem groupTags : GroupTags := by
  classical
  intro E I _ U R s J sub off apart closed
  let t (e : E) := if h : ∃ i, e ∈ J i then some h.choose else none
  have tag (i) (e) : t e = some i ↔ e ∈ J i := by
    unfold t
    split
    · rename_i h
      rw [Option.some.injEq]
      constructor
      · exact fun eq ↦ eq ▸ h.choose_spec
      intro hi
      by_contra ne
      exact Set.disjoint_left.mp (apart _ _ ne) h.choose_spec hi
    rename_i h
    exact iff_of_false (by simp) (fun hi ↦ h ⟨i,hi⟩)
  refine ⟨t,fun i e he ↦ (tag i e).mpr (sub i he),?_,?_⟩
  · intro e he
    have miss : ¬ ∃ i, e ∈ J i := by
      rintro ⟨i,hi⟩
      exact Set.disjoint_left.mp (off i) hi he
    simp [t,miss]
  have keep (i) (x) (hx : x ∈ U) : (t ⁻¹' {some i}).indicator x ∈ U := by
    rw [show t ⁻¹' {some i} = J i from Set.ext (tag i)]
    exact closed i x hx
  rintro (_|i) x hx
  · have eq : (t ⁻¹' {none}).indicator x =
        x - ∑ i, (t ⁻¹' {some i}).indicator x := by
      funext e
      rw [Pi.sub_apply,Finset.sum_apply]
      cases h : t e with
      | none => simp [h]
      | some i =>
        rw [sum_eq_single_of_mem i (mem_univ _)]
        · simp [h]
        intro j _ ne
        simp [h,Ne.symm ne]
    rw [eq]
    exact U.sub_mem hx (U.sum_mem fun i _ ↦ keep i x hx)
  exact keep i x hx

end GroupOptimization.GeneralDeltaIP.TableCut
