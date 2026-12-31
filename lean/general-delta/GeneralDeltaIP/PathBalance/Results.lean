import GeneralDeltaChallenges.SubdivisionPaths
import GeneralDeltaIP.Binary.Duality

/-! # Conservation at internal vertices of a subdivision -/

namespace GroupOptimization.GeneralDeltaIP.Subdivision

open Binary
open scoped Classical

variable {I V K : Type} [Field K] {d : I → ℕ}

private theorem entering (z : I → V) (i : I) (j : Fin (d i)) (e : Steps d) :
    target z d e = Sum.inr ⟨i,j⟩ ↔ e = ⟨i,j.castSucc⟩ := by
  obtain ⟨k,l⟩ := e
  cases l using Fin.lastCases with
  | last =>
    simp only [target,Fin.lastCases_last,reduceCtorEq,false_iff]
    rintro eq
    obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
    exact (Fin.castSucc_lt_last j).ne (eq_of_heq h).symm
  | cast l =>
    by_cases eq : k = i
    · subst k
      simp [target]
    simp [target,Sigma.mk.injEq,eq]

private theorem leaving (a : I → V) (i : I) (j : Fin (d i)) (e : Steps d) :
    source a d e = Sum.inr ⟨i,j⟩ ↔ e = ⟨i,j.succ⟩ := by
  obtain ⟨k,l⟩ := e
  cases l using Fin.cases with
  | zero =>
    simp only [source,Fin.cases_zero,reduceCtorEq,false_iff]
    rintro eq
    obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
    exact (Fin.succ_ne_zero j) (eq_of_heq h).symm
  | succ l =>
    by_cases eq : k = i
    · subst k
      simp [source]
    simp [source,Sigma.mk.injEq,eq]

/-- The potential concentrated at a path's internal vertex tests the
difference between the entering and leaving coordinates. -/
private theorem internal (a z : I → V) (i : I) (j : Fin (d i)) :
    (Pi.single (⟨i,j.castSucc⟩ : Steps d) 1 - Pi.single ⟨i,j.succ⟩ 1) ∈ paths K a z d := by
  refine ⟨Pi.single (.inr ⟨i,j⟩) 1,?_⟩
  funext e
  simp [diff,Pi.single_apply,entering,leaving]

theorem pathBalance : PathBalance := by
  intro I V K _ _ a z d y hy i j
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have h := mem_dual.mp hy _ (internal a z i j)
    rw [sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul] at h
    exact (sub_eq_zero.mp h).symm.trans ih

end GroupOptimization.GeneralDeltaIP.Subdivision
