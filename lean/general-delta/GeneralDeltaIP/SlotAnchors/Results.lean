import GeneralDeltaChallenges.SlotAdvice
import GeneralDeltaIP.PathLeaf.Results

/-! # Group differences, cross-group coincidences and common anchors -/

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset PathCube PathMarks
open scoped Classical

theorem move_fits {r n m k : ℕ} {g : Fin m → Fin k} {t : Trial r n m}
    {x y : Fin m → Bits r} (h : fits g t x) (mv : move g x y) : fits g t y := by
  obtain ⟨ok,eq,X,shape,links,mem⟩ := h
  refine ⟨ok,?_,X,shape,links,?_⟩
  · intro j l same
    rw [← eq j l same]
    by_cases fixed : x j = x l
    · rw [mv.2.2 j l same fixed,fixed,sub_self,sub_self]
    have live : g j ∈ active g x := by
      simp only [active,mem_filter,mem_univ,true_and]
      exact ⟨j,l,rfl,same.symm,fixed⟩
    rw [mv.2.1 j live,mv.2.1 l (same ▸ live)]
  intro j
  obtain ⟨a,ha⟩ := mv.1 j
  exact ha.symm ▸ mem a

theorem sameActive {r m k : ℕ} {g : Fin m → Fin k} {x y : Fin m → Bits r}
    (h : agrees g x y) : active g x = active g y := by
  have same (j l) (eq : g j = g l) : x j ≠ x l ↔ y j ≠ y l := by
    exact sub_ne_zero.symm.trans ((by rw [h j l eq] : x j - x l ≠ 0 ↔ y j - y l ≠ 0).trans
      sub_ne_zero)
  ext u
  simp only [active,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,l,a,b,d⟩
    exact ⟨j,l,a,b,(same j l (a.trans b.symm)).mp d⟩
  rintro ⟨j,l,a,b,d⟩
  exact ⟨j,l,a,b,(same j l (a.trans b.symm)).mpr d⟩

theorem trace_ok : Trace := by
  intro r m k g y z pos eq
  let C : Finset (Pair k) := univ.filter fun e ↦
    ∃ j l, g j = e.1 ∧ g l = e.2 ∧ y j = y l
  have pair (e : Pair k) : ∃ j l, e ∈ C → g j = e.1 ∧ g l = e.2 ∧ y j = y l := by
    by_cases h : e ∈ C
    · obtain ⟨j,l,hj⟩ := (mem_filter.mp h).2
      exact ⟨j,l,fun _ ↦ hj⟩
    exact ⟨⟨0,pos⟩,⟨0,pos⟩,fun he ↦ (h he).elim⟩
  choose a b hit using pair
  refine ⟨⟨C,a,b⟩,?_⟩
  funext j l
  apply propext
  let e := (g j,g l)
  change e ∈ C ∧ z j - z (a e) = z l - z (b e) ↔ y j = y l
  by_cases he : e ∈ C
  · obtain ⟨left,right,same⟩ := hit e he
    rw [and_iff_right he,← eq j _ left.symm,← eq l _ right.symm,same,sub_left_inj]
  exact ⟨fun h ↦ (he h.1).elim,fun h ↦ (he
    (mem_filter.mpr ⟨mem_univ _,j,l,rfl,rfl,h⟩)).elim⟩

theorem anchors : Anchors := by
  intro s m k α g x ok A occ live
  obtain ⟨i,hi⟩ := occ
  obtain ⟨u,hu⟩ := live
  have activeAt (j) (hj : j ∈ occurs g x A) (v) (hv : v ∈ A) :
      ∃ a b, g a = v ∧ g b = v ∧ x j a ≠ x j b := by
    have mem : v ∈ active g (x j) := by rw [(mem_filter.mp hj).2]; exact hv
    exact (mem_filter.mp mem).2
  obtain ⟨o,_⟩ := activeAt i hi u hu
  obtain ⟨L,hL,leaf⟩ := exists_leaf _ x ⟨i,hi⟩
    (fun j _ l _ ↦ ok j (mem_univ _) l (mem_univ _)) o
  have pick (v) : ∃ a, v ∈ A → g a = v ∧ a ∈ off o (x L) := by
    by_cases hv : v ∈ A
    · obtain ⟨a,b,ha,hb,ne⟩ := activeAt L hL v hv
      by_cases eq : x L a = x L o
      · exact ⟨b,fun _ ↦ ⟨hb,mem_filter.mpr ⟨mem_univ _,
          fun e ↦ ne (eq.trans e.symm)⟩⟩⟩
      exact ⟨a,fun _ ↦ ⟨ha,mem_filter.mpr ⟨mem_univ _,eq⟩⟩⟩
    exact ⟨o,fun h ↦ (hv h).elim⟩
  choose a good using pick
  exact ⟨L,hL,a,fun v hv ↦ (good v hv).1,fun j hj ne v hv w hw ↦
    leaf j hj ne _ (good v hv).2 _ (good w hw).2⟩

end GroupOptimization.GeneralDeltaIP.PathSlots
