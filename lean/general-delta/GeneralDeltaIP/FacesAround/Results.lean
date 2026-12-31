import GeneralDeltaChallenges.FacesStitch

/-! # Incident faces remain connected when the strip is restored -/

namespace GroupOptimization.GeneralDeltaIP.Faces

open Rural Angular

theorem aroundOf (ends : Ends) : Around := by
  intro E V F m n a b H p e c d q l r strip ret w around v f flat
  obtain ⟨path,tail⟩ := ends p w
  have old (i) (hi : i ∈ shed a b H p) (touch : incident a b v i) :
      (f ∘ some) (c i) = (f ∘ some) (d i) := by
    have h := flat i hi.1 touch
    rw [(ret.old i hi).1,(ret.old i hi).2] at h
    exact h
  obtain ⟨z,edges,gaps⟩ := around v (f ∘ some) old
  have touch_iff (i) : incident a b v (e i) ↔ p i.castSucc = v ∨ p i.succ = v := by
    rcases strip.across i with ⟨x,y⟩|⟨x,y⟩ <;> simp only [incident,x,y,or_comm]
  have fresh (i) (touch : incident a b v (e i)) : f none = z ∧ f (r (e i)) = z := by
    have hit := (touch_iff i).mp touch
    have gap : f (some (q (first n i))) = z := by
      apply gaps
      rwa [(path i).1,(path i).2]
    have eq := flat (e i) (strip.edges i) touch
    rw [(ret.fresh i).1,(ret.fresh i).2] at eq
    rw [(ret.fresh i).2]
    exact ⟨eq.trans gap,gap⟩
  refine ⟨z,?_,?_⟩
  · intro i hi touch
    rw [strip.cover] at hi
    rcases hi with h|⟨j,rfl⟩
    · rw [(ret.old i h).1,(ret.old i h).2]
      exact edges i h touch
    rw [(ret.fresh j).1]
    exact fresh j touch
  intro i hit
  cases i using Fin.cases with
  | zero =>
    have turn : finRotate (n+2) 0 = (0 : Fin (n+1)).succ := by
      change finRotate _ (Fin.castSucc 0) = _
      simp
    simp only [turn,ring,Fin.cons_zero,Fin.cons_succ] at hit
    rw [frame,Fin.cons_zero]
    rcases hit with left|right
    · exact (fresh 0 ((touch_iff _).mpr (.inl left))).1
    exact (fresh (Fin.last m) ((touch_iff _).mpr (.inr right))).1
  | succ j =>
    rw [frame,Fin.cons_succ]
    apply gaps (rest m j)
    rwa [(tail j).1,(tail j).2]

end GroupOptimization.GeneralDeltaIP.Faces
