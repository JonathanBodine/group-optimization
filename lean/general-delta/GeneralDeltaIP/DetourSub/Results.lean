import GeneralDeltaChallenges.DetourWall

/-! # Constancy after deleting an unsubdivided link -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Relations BoxGrid Subdivision
open scoped Classical

/-- The indicator of a fiber tests equality in any target type. -/
theorem constant : Constant := by
  intro E V K a z e bypass w flat v u
  let bit (x : K) : ZMod 2 := if x = w u then 1 else 0
  have eq : bit (w v) = bit (w u) :=
    bypass (bit ∘ w) (fun i _ _ ↦ congrArg bit (flat i.val i.property)) v trivial u trivial
  by_contra ne
  simp [bit,ne] at eq

theorem subdivided : Subdivided := by
  intro E V a z D l direct bypass w flat
  have step (i : E) (ne : i ≠ l) (j : Fin (D i+1)) :
      w (source a D ⟨i,j⟩) = w (target z D ⟨i,j⟩) :=
    flat ⟨⟨i,j⟩,fun eq ↦ ne (congrArg Sigma.fst eq)⟩ trivial trivial
  have along (i : E) (ne : i ≠ l) (j : Fin (D i+1)) :
      w (Sum.inl (a i)) = w (source a D ⟨i,j⟩) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      simpa only [source,target,Fin.lastCases_castSucc,Fin.cases_succ] using
        ih.trans (step i ne j.castSucc)
  have ends (i : E) (ne : i ≠ l) : w (Sum.inl (a i)) = w (Sum.inl (z i)) := by
    simpa only [target,Fin.lastCases_last] using
      (along i ne (Fin.last _)).trans (step i ne _)
  have sites := constant a z l bypass (fun v ↦ w (Sum.inl v)) ends
  have same (v) : w v = w (Sum.inl (a l)) := by
    rcases v with v|⟨i,j⟩
    · exact sites _ _
    have ne : i ≠ l := by
      intro eq
      exact (Nat.not_lt_zero _) (j.isLt.trans_eq ((congrArg D eq).trans direct))
    exact (along i ne j.succ).symm.trans (sites _ _)
  exact fun v _ u _ ↦ (same v).trans (same u).symm

end GroupOptimization.GeneralDeltaIP.Detour
