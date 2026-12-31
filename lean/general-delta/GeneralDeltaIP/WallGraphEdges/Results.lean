import GeneralDeltaChallenges.WallGraphEdges

/-! # Distinct edges along subdivided paths -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Interior Subdivision

variable {E H : Type} {l r : E → H} {d : E → ℕ} {i j : Steps d}

private theorem same_source (eq : source l d i = source l d j) :
    i = j ∨ (i.2.val = 0 ∧ j.2.val = 0 ∧ l i.1 = l j.1) := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  cases u using Fin.cases <;> cases v using Fin.cases <;>
    simp only [source,Fin.cases_zero,Fin.cases_succ,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq] at eq
  · exact .inr ⟨rfl,rfl,eq⟩
  obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
  exact .inl (by rw [eq_of_heq h])

private theorem same_target (eq : target r d i = target r d j) :
    i = j ∨ r i.1 = r j.1 := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  cases u using Fin.lastCases <;> cases v using Fin.lastCases <;>
    simp only [target,Fin.lastCases_last,Fin.lastCases_castSucc,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq] at eq
  · exact .inr eq
  obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
  exact .inl (by rw [eq_of_heq h])

private theorem follows (eq : source l d i = target r d j) :
    (i.2.val = 0 ∧ l i.1 = r j.1) ∨ (i.1 = j.1 ∧ i.2.val = j.2.val + 1) := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  cases u using Fin.cases <;> cases v using Fin.lastCases <;>
    simp only [source,target,Fin.cases_zero,Fin.cases_succ,Fin.lastCases_last,
      Fin.lastCases_castSucc,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at eq
  · exact .inl ⟨rfl,eq⟩
  obtain ⟨rfl,h⟩ := Sigma.mk.inj eq
  exact .inr ⟨rfl,by rw [eq_of_heq h]; rfl⟩

private theorem same_step (h : i.1 = j.1) (eq : i.2.val = j.2.val) : i = j := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  change a = b at h
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext eq)

theorem simpleSteps : SimpleSteps := by
  intro E H l r d distinct
  constructor
  · intro i eq
    rcases follows eq with ⟨_,loop⟩ | ⟨_,inc⟩
    · exact distinct.1 _ loop
    omega
  rintro i j (⟨a,b⟩|⟨a,b⟩)
  · rcases same_source a with eq|⟨hi,hj,h⟩
    · exact eq
    rcases same_target b with eq|k
    · exact eq
    exact same_step (distinct.2 _ _ (.inl ⟨h,k⟩)) (hi.trans hj.symm)
  rcases follows a with ⟨hi,h⟩|⟨e,inc⟩ <;>
    rcases follows b.symm with ⟨hj,k⟩|⟨f,inc'⟩
  · exact same_step (distinct.2 _ _ (.inr ⟨h,k.symm⟩)) (hi.trans hj.symm)
  · exact (distinct.1 _ (h.trans (congrArg r f))).elim
  · exact (distinct.1 _ (k.trans (congrArg r e))).elim
  omega

theorem edges : Edges := by
  intro M V E H a b X l r d p distinct inj adj
  choose f sub joins using adj
  refine ⟨⟨d,p,f,inj,?_,sub,joins⟩⟩
  intro i j eq
  have hj := joins j
  rw [← eq] at hj
  apply (simpleSteps l r d distinct).2
  rcases joins i with ⟨u,v⟩|⟨u,v⟩ <;> rcases hj with ⟨w,x⟩|⟨w,x⟩
  · exact .inl ⟨inj (u.symm.trans w),inj (v.symm.trans x)⟩
  · exact .inr ⟨inj (u.symm.trans w),inj (v.symm.trans x)⟩
  · exact .inr ⟨inj (v.symm.trans x),inj (u.symm.trans w)⟩
  exact .inl ⟨inj (v.symm.trans x),inj (u.symm.trans w)⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
