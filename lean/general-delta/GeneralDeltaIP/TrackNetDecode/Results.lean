import GeneralDeltaChallenges.TrackNetRoute

/-! # Decoding a shortest incidence path into a return route -/

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Function Track Jump
open scoped Classical

theorem decode : Decode := by
  intro R C S T K n m A L U a i D x y out det p q first last path
  let track : Bool ⊕ K → K := Sum.elim (fun _ ↦ a) id
  have left (j : Fin (m+1)) : stepRole L U D x y (p j.castSucc) (q j) :=
    (path.2.2 _ _).mpr (.inl rfl)
  have right (j : Fin (m+1)) : stepRole L U D x y (p j.succ) (q j) :=
    (path.2.2 _ _).mpr (.inr rfl)
  have read {r : Bool ⊕ K} {c : C} (h : stepRole L U D x y r c) :
      contacts L (track r) c ∧ Sum.inr c ∈ D := by
    rcases r with (_ | _) | b
    · change c = x at h
      exact h.symm ▸ ⟨det.enter, det.first⟩
    · change c = y at h
      exact h.symm ▸ ⟨det.leave, det.last⟩
    · exact ⟨h.2.1,h.2.2.1⟩
  have notLast (j : Fin (m+1)) : p j.castSucc ≠ .inl true := by
    intro h
    have eq := path.1 (h.trans last.symm)
    exact (Fin.castSucc_lt_last j).ne eq
  let recover (b : K) : Bool ⊕ K := if b = a then .inl false else .inr b
  have recover_left (j : Fin (m+1)) : recover (track (p j.castSucc)) = p j.castSucc := by
    have h := left j
    have ne := notLast j
    rcases he : p j.castSucc with (_ | _) | b
    · simp [recover,track]
    · exact (ne he).elim
    · rw [he] at h
      have nb : b ≠ a := fun eq ↦ out (eq ▸ h.1)
      simp [recover,track,nb]
  refine ⟨by rw [comp_apply, first]; rfl, ⟨?_,?_⟩, path.2.1,
    fun j ↦ (read (left j)).2, fun j ↦ ⟨(read (left j)).1, (read (right j)).1⟩,
    ?_, ?_, ?_⟩
  · rw [comp_apply, comp_apply, first, last]; rfl
  · intro u v h
    change track (p u.castSucc) = track (p v.castSucc) at h
    exact Fin.castSucc_injective _ (path.1 ((recover_left u).symm.trans
      ((congrArg recover h).trans (recover_left v))))
  · have h := left 0
    rw [Fin.castSucc_zero, first] at h
    change q 0 = x at h
    rw [h]
    exact det.low
  · have h := right (Fin.last m)
    rw [Fin.succ_last, last] at h
    change q (Fin.last m) = y at h
    rw [h]
    exact det.high
  · intro j
    have enter := right j.castSucc
    have leave := left j.succ
    rw [Fin.succ_castSucc] at enter
    simp only [comp_apply]
    rcases he : p j.succ.castSucc with (_ | _) | b
    · have eq := path.1 (he.trans first.symm)
      simp at eq
    · exact (notLast _ he).elim
    · rw [he] at enter leave
      exact ⟨⟨enter.1,enter.2.2.2⟩,⟨leave.1,leave.2.2.2⟩⟩

end GroupOptimization.GeneralDeltaIP.TrackNet
