import GeneralDeltaChallenges.TrackPlan
import GeneralDeltaIP.TrackAlign.Results
import GeneralDeltaIP.BorderTranspose.Results

/-! # Gap orders as threshold axes of the transposed chart -/

namespace GroupOptimization.GeneralDeltaIP.Track

open Border Function
open scoped Classical

private theorem opposite : ∀ x y : ZMod 2, x ≠ y ↔ x = y + 1 := by decide

theorem contactAxis : ContactAxis := by
  intro R C S T K I A n L a p ht hit i j lt
  obtain ⟨r,place,pos⟩ := ht a _ (hit j)
  refine ⟨r,place,?_,?_⟩
  · intro u le
    change A.entry r (p u) = L.base a (p u) + 1
    rw [← opposite, ne_eq, L.read a r _ place]
    have h : L.gap a (p u) < L.gap a (p j) := lt_of_le_of_lt le lt
    omega
  intro u le
  change A.entry r (p u) ≠ L.base a (p u) + 1
  rw [ne_eq, ← opposite, ne_eq, not_not, L.read a r _ place]
  exact lt_of_lt_of_le (show L.pos r < L.gap a (p j) by omega) le

theorem contactCuts : ContactCuts := by
  intro h
  obtain ⟨r,cut⟩ := align h
  refine ⟨r,?_⟩
  intro R C S T K _ _ _ A n L a b validA hs ht tightL
  by_cases eq : a = b
  · subst b
    refine ⟨∅,∅,by simp,?_⟩
    exact fun _ _ ↦ .inl (fun _ _ _ _ lt ↦ lt.le)
  let p : shared L a b → C := Subtype.val
  have dis : Disjoint (cell L.place a) (cell L.place b) :=
    Set.disjoint_left.mpr fun i ha hb ↦ eq ((show L.place i = a from ha).symm.trans hb)
  exact cut ht hs (transposeChart A) p _ _ _ _ _ _ (transposeValid A validA)
    Subtype.val_injective dis (contactAxis L a p tightL (fun i ↦ i.property.1))
      (contactAxis L b p tightL (fun i ↦ i.property.2))

end GroupOptimization.GeneralDeltaIP.Track
