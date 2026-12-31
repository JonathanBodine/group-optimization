import GeneralDeltaChallenges.RailsOrder

/-! # The strict order and cohorts determined by uniform comparisons -/

namespace GroupOptimization.GeneralDeltaIP.Rails

open Records SquareTest
open scoped Classical

variable {I : Type} {n m : ℕ} {v : Fin m → I → Rim n}

private theorem falls (ord : Orderly v) {a b : I} (h : ¬rises v a b)
    (i j : Fin m) (lt : i < j) : v j b < v i a := by
  apply lt_of_le_of_ne _ (ord.apart i j lt a b).symm
  exact le_of_not_gt fun e ↦ h fun u w uw ↦ (ord.pair i j u w lt uw a b).mp e

theorem compare : Compare := by
  intro I m n v size ord
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  let k : Fin m := ⟨2, by omega⟩
  have ij : i < j := by simp [i, j, Fin.lt_def]
  have jk : j < k := by simp [j, k, Fin.lt_def]
  constructor
  · intro a b c ab bc u w uw
    exact (ord.pair i k u w (ij.trans jk) uw a c).mp ((ab _ _ ij).trans (bc _ _ jk))
  · intro a b c ab bc ac
    exact (ac _ _ (ij.trans jk)).not_gt ((falls ord bc _ _ jk).trans (falls ord ab _ _ ij))
  · intro a b
    constructor
    · exact fun h ↦ ⟨fun u w _ ↦ h u w, fun rev ↦ (h j i).not_gt (rev _ _ ij)⟩
    rintro ⟨ab, ba⟩ u w
    rcases lt_trichotomy u w with lt | rfl | gt
    · exact ab _ _ lt
    · apply (ord.atOne i u a b).mp
      by_contra miss
      have first := le_of_not_gt miss
      have second := le_of_not_gt (mt (ord.atOne i j a b).mpr miss)
      exact (falls ord ba _ _ ij).not_ge (first.trans ((ab _ _ ij).le.trans second))
    · exact falls ord ba _ _ gt

private theorem symmetricRise (rules : Rules v) {a b : I} :
    together v a b ↔ (rises v a b ↔ rises v b a) := by
  rw [together, rules.all, rules.all]
  tauto

private theorem sharedRise (rules : Rules v) {a b : I} (h : together v a b) :
    rises v a a ↔ rises v a b := by
  have sym := (symmetricRise rules).mp h
  exact ⟨fun aa ↦ Classical.byContradiction fun ab ↦ rules.opposite ab (mt sym.mpr ab) aa,
    fun ab ↦ rules.trans ab (sym.mp ab)⟩

theorem cohorts : Cohorts := by
  intro I m n v size ord
  have rules := compare v size ord
  have same {a b : I} (h : together v a b) : rises v a a ↔ rises v b b :=
    (sharedRise rules h).trans (((symmetricRise rules).mp h).trans
      (sharedRise rules h.symm).symm)
  refine ⟨⟨fun _ ↦ (symmetricRise rules).mpr Iff.rfl, fun h ↦ h.symm, ?_⟩, ?_⟩
  · intro a b c ab bc
    apply (symmetricRise rules).mpr
    have ba := sharedRise rules ab.symm
    have cb := sharedRise rules bc
    have rev := (symmetricRise rules).mp ab
    have fwd := (symmetricRise rules).mp bc
    by_cases bb : rises v b b
    · exact iff_of_true (rules.trans (rev.mpr (ba.mp bb)) (cb.mp bb))
        (rules.trans (fwd.mp (cb.mp bb)) (ba.mp bb))
    · exact iff_of_false (rules.opposite (mt (fun h ↦ ba.mpr (rev.mp h)) bb) (mt cb.mpr bb))
        (rules.opposite (mt (fun h ↦ cb.mpr (fwd.mpr h)) bb) (mt ba.mpr bb))
  · intro a b ab
    refine ⟨by simp only [forward, same ab], ?_⟩
    intro i j lt
    by_cases aa : rises v a a
    · simpa [before, forward, aa] using (sharedRise rules ab).mp aa i j lt
    · simpa [before, forward, aa] using falls ord (mt (sharedRise rules ab).mpr aa) i j lt

end GroupOptimization.GeneralDeltaIP.Rails
