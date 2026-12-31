import GeneralDeltaChallenges.OrientedGap
import GeneralDeltaIP.OrientedCoordinates.Results
import GeneralDeltaIP.RolesLines.Results

/-! # Existence of the next segment and uniqueness of its predecessor -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Roles

variable {h k : ℕ} {F : Frame h k} {d : Bool} {i j t : ℤ}

private theorem compareSites (hi : inside F i) (hj : inside F j)
    (eq : track F i = track F j) (ne : i ≠ j) : left F d i j ∨ left F d j i := by
  apply (interval F d i j).2.2.1 eq
  intro same
  apply ne
  rw [← site_val F i hi.1 hi.2, ← site_val F j hj.1 hj.2, same]

theorem nextGap : Next := by
  intro h k F d i hi existsLater
  have ex : ∃ j, gap F d i j := by
    let S := {t | later F d i t}
    have fin : S.Finite :=
      (Set.finite_Icc (0 : ℤ) F.n).subset (fun _ ht ↦ ht.1)
    obtain ⟨j,hj,minimal⟩ := Set.exists_min_image S (fun t ↦ pos F d t false) fin existsLater
    change later F d i j at hj
    refine ⟨j,hi,hj,?_⟩
    intro t ht
    by_cases e : t = j
    · exact Or.inl e
    right
    exact (compareSites hj.1 ht.1 (hj.2.1.symm.trans ht.2.1) (Ne.symm e)).resolve_right
      (fun lt ↦ (minimal t ht).not_gt (lt false false))
  rw [nextSite, dite_eq_left ex]
  exact ex.choose_spec

private theorem noEarlier (a : gap F d i t) (b : gap F d j t) (lt : left F d i j) :
    False := by
  have jt := b.2.1.2.2 false false
  rcases a.2.2 j ⟨b.1,a.2.1.2.1.trans b.2.1.2.1.symm,lt⟩ with eq | back
  · subst j
    exact lt_irrefl _ jt
  · exact jt.not_gt (back false false)

theorem uniqueGap : Oriented.Unique := by
  intro h k F d i j t a b
  by_contra ne
  exact (compareSites (d := d) a.1 b.1 (a.2.1.2.1.trans b.2.1.2.1.symm) ne).elim
    (noEarlier a b) (noEarlier b a)

end GroupOptimization.GeneralDeltaIP.Oriented
