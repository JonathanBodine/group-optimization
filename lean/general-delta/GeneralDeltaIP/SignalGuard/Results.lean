import GeneralDeltaChallenges.SignalGuard
import GeneralDeltaIP.SignalRoute.Results
import GeneralDeltaIP.SignalAtoms.Results
import GeneralDeltaIP.SignalCompose.Results

/-! # Testing the two boundary states of a route -/

namespace GroupOptimization.GeneralDeltaIP.Signal

theorem guard : Guard := by
  intro R C S T _ _ P o D E F r finD finE act
  have start := compose P o _ _ _ _ (checkCols P o D finD) act
    (fun _ _ _ _ _ _ h _ g _ ↦ h.1.trans g.1.symm)
  have both := compose P o _ _ _ _ start (checkCols P o E finE)
    (fun _ _ _ _ _ _ _ h _ g ↦ h.1.symm.trans g.1)
  refine rewriteRule P o _ _ _ _ both (by simp) ?_
  intro x z a b
  constructor
  · rintro ⟨c, ⟨d, ⟨rfl, left⟩, run⟩, rfl, right⟩
    exact ⟨left, right, run⟩
  · rintro ⟨left, right, run⟩
    exact ⟨b, ⟨a, ⟨rfl, left⟩, run⟩, rfl, right⟩

theorem guardRoute : GuardRoute := by
  intro C S T _ n k P o D E p q links small hp hq
  choose col test using fun i : Fin n ↦ links i.castSucc i.succ rfl
  have run := route P o p q links small hp hq
  have both := guard P o (col '' D) (col '' E) _ _
    (D.toFinite.image col) (E.toFinite.image col) run
  refine rewriteRule P o _ _ _ _ both id ?_
  intro x z a b
  simp only [guarded, Set.forall_mem_image, test, through, joinEnds]

end GroupOptimization.GeneralDeltaIP.Signal
