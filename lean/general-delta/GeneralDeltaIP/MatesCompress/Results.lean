import GeneralDeltaIP.MatesCompress.Basic
import GeneralDeltaIP.SignalRouting.Results

/-! # A proper embedding contradicts admissibility -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem compression : Compression := by
  intro S T _ n m d M N D E g P Q h p q
  obtain ⟨A,route⟩ := correspondence h.toAligned
  refine ⟨A,?_,?_⟩
  · intro z
    obtain ⟨t,ok,out⟩ := p.read 0 z
    obtain ⟨v,eq,join,ok'⟩ := liftValues h q.skip _ _ _ ok
    obtain ⟨x,xv,rep,_⟩ := q.restore _ _ _ ok'
    refine ⟨x,?_,?_⟩
    · rw [← xv,route,eq,diagonalTest]
      exact ⟨join,rfl⟩
    have same : D.report = E.report := congrArg (fun a ↦ a.2.1) h.head
    rw [← rep,← same,out]
    funext i
    simp [evaluate]
  intro x hx
  obtain ⟨join,di⟩ := (route _).mp hx
  obtain ⟨t,ok,_⟩ := q.read x 0
  obtain ⟨y,eq,_,nil⟩ := p.restore _ _ _ (restrictValues h q.skip _ _ _ join ok)
  rw [eq,diagonalTest] at di
  have same : D.blank = E.blank := congrArg Prod.fst h.head
  have zero := (endRules P).1 0 0 0 0
  rw [zero_add,zero_add,CharTwo.add_self_eq_zero] at zero
  rw [di,zero] at eq
  have van := vanish h _ _ join eq ok (q.zero t (by rw [← same]; exact nil di))
  apply (diagonalTest Q _ 0).mp
  rw [van]
  exact fun _ ↦ rfl

theorem noGrowth : NoGrowth := by
  intro S T _ n m d M N D E g P Q h p q path good
  obtain ⟨A,sol⟩ := compression h p q
  by_contra! lt
  exact noRouting Q A path good (by omega) sol

end GroupOptimization.GeneralDeltaIP.Mates
