import GeneralDeltaChallenges.TransferOrient
import GeneralDeltaIP.ExchangeLine.Results
import GeneralDeltaIP.SignalEnds.Results
import GeneralDeltaIP.AlignmentSubstitute.Results

/-! # Testing a singleton incidence on a finite window of the line -/

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Console Exchange

theorem singleTestOf (finite : FiniteSingle) : Alignment.SingleTest := by
  intro R C S T _ _ A good _ across p q line c i alone r hit
  obtain ⟨b, large, test⟩ := finite (S := S) (T := T)
  obtain ⟨d, n, u, v, left, right, space⟩ := window b i i le_rfl
  unfold positions at left right
  have eq : v = u := Fin.ext (by omega)
  subst v
  let P := portion A p (fun _ : Unit ↦ r) d n
  let Q := columns q d n
  obtain ⟨valid, path⟩ := sectionLine A p q (fun _ : Unit ↦ r) good line d n
  let w := fun j : Fin n ↦ A.jump r (q (positions d j))
  let h := Signal.integrate w
  have par : parity P Q h := (Signal.integrateStep w).2
  have change (j : Fin n) : h j.castSucc ≠ h j.succ ↔ A.jump r (q (positions d j)) = 1 := by
    rw [show A.jump r (q (positions d j)) = h j.castSucc + h j.succ from
      ((Signal.integrateStep w).2 j).symm]
    exact (by decide : ∀ x y : ZMod 2, x ≠ y ↔ x+y = 1) _ _
  have near : tight h := by
    intro j k hj hk
    have close := abs_le.mp (across q _ (Alignment.reverseLine A p q line) r
      (positions d j) (positions d k) ((change j).mp hj) ((change k).mp hk))
    unfold positions at close
    omega
  have single : singletonAt P c u := by
    refine ⟨hit, fun j ↦ ?_⟩
    change A.jump (p (positions d j)) c = 1 ↔ j = u
    rw [alone (positions d j), Fin.ext_iff]
    unfold positions
    omega
  have both := test P Q h valid path par near c u space single
  unfold room at space
  let l : Fin n := ⟨u.val-1, by omega⟩
  let t : Fin n := ⟨u.val, by omega⟩
  have before := (change l).mp (both l (.inr (Fin.ext (by simp [l]; omega))))
  have after := (change t).mp (both t (.inl (Fin.ext rfl)))
  rw [show positions d l = i-1 by simp [positions, l]; omega] at before
  rw [show positions d t = i from left] at after
  exact ⟨before, after⟩

end GroupOptimization.GeneralDeltaIP.Transfer
