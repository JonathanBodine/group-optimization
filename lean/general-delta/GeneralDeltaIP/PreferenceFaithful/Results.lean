import GeneralDeltaChallenges.PreferenceLeast
import GeneralDeltaIP.OrientedTest.Results

/-! # Recovering the proposal from a direction of the sample -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Preference

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles Oriented GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

private theorem selectDir (F : Frame h k) (d : Bool) (i : ℤ) (a : Bool)
    (e : a = !entry F d i) : decide (a = entry F false i) = d := by
  subst a
  cases d
  · simp
  have h := (interval F false i i).2.1
  change entry F true i = _ at h
  simp [h]

theorem faithfulOf (closest : Closest) (turnEq : Turn) : Faithful := by
  intro h k X A P obs loc i b
  obtain ⟨d,prog⟩ := direction i b
  obtain ⟨j,tag,pass⟩ := passageExists i b d prog
  obtain ⟨u,nearby,select⟩ := closest obs loc i j b d pass
  obtain ⟨e,advance,facing⟩ := turnEq obs i u b d prog nearby.1
  refine ⟨u,nearby,?_⟩
  filter_upwards [firstFace obs i b d prog,firstFace obs u b e advance,
    i.room 0,select,facing] with x src dst bounds chosen turnDir
  have coord := site_val (A.world x) (i.idx x) bounds.1.le (by omega)
  have dir := selectDir (A.world x) d (i.idx x) (face P i (!b))
    (by rw [src]; cases b <;> simp [face])
  have nextPos : j.idx x = nextSite (A.world x) d (i.idx x) := congrFun tag x
  dsimp only [proposal]
  rw [coord,dir,← nextPos,chosen,turnDir,dst]

end GroupOptimization.GeneralDeltaIP.Preference
