import GeneralDeltaChallenges.JumpShortcut
import GeneralDeltaIP.JumpRows.Results
import GeneralDeltaIP.JumpRecover.Results

namespace GroupOptimization.GeneralDeltaIP.Jump

open Function Border Track Packet

theorem simpleSubpath : SimpleSubpath := by
  intro K m l p u hp inj first last
  refine ⟨by rw [comp_apply, comp_apply, first, last, hp.1], ?_⟩
  have off (i : Fin (l+1)) : u i.castSucc ≠ Fin.last (m+1) := by
    rw [← last]
    exact inj.ne (Fin.castSucc_lt_last i).ne
  intro i j eq
  rcases overlap p hp _ _ eq with same | ⟨_, bad⟩ | ⟨bad, _⟩
  · exact Fin.castSucc_injective _ (inj same)
  · exact (off j bad).elim
  · exact (off i bad).elim

theorem restore : Restore := by
  intro R C S T K n k m l r A L p x z b B inj rep visits prog u v edges first last W
  have read (i j) (adj : arc B (u i) (v j)) (a : Fin r) :=
    recover L B z x p rep visits.atRole _ _ adj _ _ _ (W.low a) (W.high a)
  let q := fun a ↦ x (W.mid a) ∘ v
  have left (a) : start L (p ∘ u) q a ∈
      zone (loc L z (u 0) (W.prev a)) (loc L z (u 0) (W.post a)) :=
    (read _ _ (edges 0).1 a).2
  have right (a) : finish L (p ∘ u) q a ∈
      zone (loc L z (u (Fin.last (l+1))) (W.prev a)) (loc L z (u (Fin.last (l+1))) (W.post a)) :=
    (read _ _ (edges (Fin.last l)).2 a).2
  refine ⟨?_, ?_, (separated _ W _ _ (prog _) left left).1,
    (separated _ W _ _ (prog _) right right).1, ?_, ?_⟩
  · exact fun i a ↦ ⟨(read _ _ (edges i).1 a).1, (read _ _ (edges i).2 a).1⟩
  · have inc : StrictMono W.mid := fun i j lt ↦
      (W.high i).trans ((W.sep i j lt).trans (W.low j))
    intro i j ne s t eq
    have same : (W.mid i, v s) = (W.mid j, v t) := inj eq
    exact ne (inc.injective (congrArg Prod.fst same))
  · have cross : crosses b (loc L z (u 0)) (loc L z (u (Fin.last (l+1)))) := by
      rw [first, last]
      exact visits.apart
    exact stillCross _ _ W _ _ b cross left right
  · intro i
    exact (separated _ W _ _ (prog (u i.succ.castSucc))
      (fun a ↦ (read _ _ (edges i.castSucc).2 a).2)
      (fun a ↦ (read _ _ (edges i.succ).1 a).2)).2

end GroupOptimization.GeneralDeltaIP.Jump
