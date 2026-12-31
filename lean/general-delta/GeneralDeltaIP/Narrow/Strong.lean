import GeneralDeltaIP.Narrow.Call
import GeneralDeltaIP.NormalizeCode.Basic
import GeneralDeltaIP.Normal.Basic

/-!
# A strongly polynomial algorithm from pricing short inputs

The demand test is made before calling the solver. On its positive
branch both the equations and the prices can be shortened independently.
On its negative branch there is no query.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open scoped Classical

variable {D g a : ℕ}

theorem NarrowAt.execute (solve : NarrowAt D g a) {Ω : Type*} {E : Env Ω}
    {J : Ω → Center.Data} (arg : Act E (fun i ↦ (J i).input))
    (size : Time E.N (fun i ↦ (J i).size)) (ok : ∀ i, Eligible D g a (J i)) :
    Computes E fun i out ↦ ∃ z, out = .ipAnswer z ∧ (J i).problem.Correct z := by
  have prep := Normal.prepareAct (J := J) arg ok
  let C := fun i ↦ Normal.Ready (ok i)
  refine branchAct (C := C) prep.fst ?_ ?_
  · let T := fun i : {i // C i} ↦ Normal.data (ok i.val)
    obtain ⟨v,hv,res⟩ := solve.call (J := T) (actOn prep.snd C) (size.pull Subtype.val)
      (fun i ↦ Normal.eligible (ok i.val)) (fun i ↦ Normal.bound (ok i.val))
      (fun i r ↦ (i.property r).2)
    refine ⟨v,hv,fun i ↦ ?_⟩
    obtain ⟨z,eq,hz⟩ := res i
    exact ⟨z,eq,(Normal.correct (ok i.val) i.property z).mp hz⟩
  have no := (actOn arg.snd.fst.len (fun i ↦ ¬ C i)).bool false
  exact ⟨_,no.pair no,fun i ↦ ⟨.infeasible,rfl,Normal.infeasible (ok i.val) i.property⟩⟩

theorem NarrowAt.strong (solve : NarrowAt D g a) : StrongAt D g a := by
  let Ω := {J : Center.Data // Eligible D g a J}
  let J : Ω → Center.Data := Subtype.val
  let N := fun i ↦ (J i).size
  let src := fun i ↦ (J i).input
  have words : Time N (fun i ↦ (src i).words) := centerInputWords.pull J
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨_,out,ok⟩ := NarrowAt.execute (Ω := Ω) (E := E) (J := J) solve arg
    (show Time N N from Small.base) (fun i : Ω ↦ i.property)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i out ↦ ∃ z, out = .ipAnswer z ∧ (J i).problem.Correct z) out ok
  exact ⟨q,d,e,fun K h ↦ run ⟨K,h⟩⟩

theorem pricingEquivalence : PricingEquivalence :=
  fun _ _ _ ↦ ⟨⟨BinarySolverAt.narrow, fun h ↦ h.strong.binary⟩,
    ⟨NarrowAt.strong, fun h ↦ h.binary.narrow⟩⟩

end GroupOptimization.GeneralDeltaIP.Pricing
