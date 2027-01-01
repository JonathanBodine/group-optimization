import GeneralDeltaIP.Paper3.TutteLabel
import GeneralDeltaIP.Paper3.TutteRelabel
import GeneralDeltaIP.Paper3.TutteRemove

/-!
# A nonregular binary space has a nonregular minor on at most seven elements
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical


/-- We only need a bound on the size of the obstruction, without classifying
the obstructions or assuming a matroid representation theorem. -/
theorem tiny_obstruction {E : Type} [Fintype E] {U : Space E} (bad : ¬ Regular U) :
    ∃ (L : Type) (_ : Fintype L) (V : Space L),
      Fintype.card L ≤ 7 ∧ HasMinor U V ∧ ¬ Regular V := by
  let R (n : ℕ) := ∃ (L : Type) (_ : Fintype L) (V : Space L),
    Fintype.card L = n ∧ HasMinor U V ∧ ¬ Regular V
  have ex : ∃ n, R n := ⟨_,E,inferInstance,U,rfl,Minor.refl.has,bad⟩
  obtain ⟨L,fl,V,card,minor,fail⟩ := Nat.find_spec ex
  have proper {S : Type} [Fintype S] {W : Space S}
      (small : Fintype.card S < Fintype.card L) (h : HasMinor V W) : Regular W := by
    by_contra contra
    exact Nat.find_min ex (card ▸ small) ⟨S,inferInstance,W,rfl,minor.trans h,contra⟩
  refine ⟨L,fl,V,?_,minor,fail⟩
  obtain ⟨I,J,fi,fj,e,B,eq⟩ := labelled V
  have no : ¬ Signable B := by
    intro good
    apply fail
    rw [← regular_copies_equiv_iff e,← eq]
    exact sign_regular good
  have base : HasMinor V (graph B) := by rw [eq]; exact Minor.refl.has.relabel e
  rw [← Fintype.card_congr e,Fintype.card_sum]
  refine tiny ?_ no
  intro T h
  constructor
  · intro i
    apply regular_sign
    refine proper ?_ ((base.trans h.minor).trans (remove_row _ _))
    rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_sum]
    exact Nat.add_lt_add_right (card_away_lt i) _
  intro j
  apply regular_sign
  refine proper ?_ ((base.trans h.minor).trans (remove_col _ _))
  rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_sum]
  exact Nat.add_lt_add_left (card_away_lt j) _

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
