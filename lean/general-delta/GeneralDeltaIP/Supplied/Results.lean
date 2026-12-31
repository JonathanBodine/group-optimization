import GeneralDeltaIP.Supplied.Build
import GeneralDeltaIP.BranchCode.Results

/-! # The supplied TU comparison, including the case of at most one gain -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem suppliedReduction : SuppliedReduction := by
  intro D g k a hD split
  have solve := stackPricing a (Comparison.entryBound D k) g (gainBound D k a)
    (gainBound_pos k a hD) split
  obtain ⟨q,d,e,run⟩ := panelTransfer _ k 1 (Comparison.entryBound D k) solve
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (u : A) : ∃ F : Comparison, F.Promised D g k a ∧
      ∃ (I : Box F.n) (c : Fin F.n → ℤ),
        ¬ Runs u.1 u.2.1 u.2.2 (cost (F.input I c)) (F.input I c) (F.optimal I c) := by
    by_contra h
    exact bad ⟨u.1,u.2.1,u.2.2,fun F hf I c ↦ not_not.mp fun hv ↦ h ⟨F,hf,I,c,hv⟩⟩
  choose F h I c hn using failure
  let src := fun i ↦ (F i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨j,r,P,W,code,valid⟩ := Comparison.build (I := I) (c := c) h arg
  have call : Procedure (fun i ↦ ((F i).panel (P i) (W i)).input (I i) (c i))
      (fun i ↦ (F i).optimal (I i) (c i)) :=
    ⟨q,d,e,fun i ↦ run _ (valid i) (I i) (c i)⟩
  obtain ⟨p,s,t,answer⟩ := call.pre code
  exact hn (p,s,t) (answer (p,s,t))

theorem suppliedOne : SuppliedOne :=
  fun D g k hD ↦ suppliedReduction D g k 1 hD
    (singleSplitting _ (gainBound_pos k 1 hD))

end GroupOptimization.GeneralDeltaIP.Gain
