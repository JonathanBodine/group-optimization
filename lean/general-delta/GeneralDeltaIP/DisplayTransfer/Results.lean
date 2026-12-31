import GeneralDeltaIP.DisplayTransfer.Build
import GeneralDeltaIP.DisplayExact.Results
import GeneralDeltaIP.BranchCode.Results

/-! # An algorithm given an encoded, nearby comparison

The parameters, program and polynomial degrees are chosen before
the dimensions, equation matrices and comparison display.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin Comparison

theorem displayTransfer : DisplayTransfer := by
  intro E F D pos rep split base g k
  obtain ⟨B,hB,ok⟩ := certified pos rep split k
  have hd := pos.trans_le (show D ≤ capStack D k from le_max_left _ _)
  have solve := displayExact E D base k (maxEntry (capJoint D k)) g B (capStack D k) hB hd
  obtain ⟨q,d,e,run⟩ := panelTransfer _ k (maxEntry D) (maxEntry (capJoint D k)) solve
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (u : A) : ∃ (J : Comparison) (z : Value), J.Close E D g k z ∧
      ∃ (I : Box J.n) (c : Fin J.n → ℤ),
        ¬ Runs u.1 u.2.1 u.2.2 (cost (J.encoded z I c)) (J.encoded z I c) (J.optimal I c) := by
    by_contra h
    exact bad ⟨u.1,u.2.1,u.2.2,fun J z hj I c ↦ not_not.mp fun hv ↦ h ⟨J,z,hj,I,c,hv⟩⟩
  choose J z h I c hn using failure
  let src := fun i ↦ (J i).encoded (z i) (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨j,r,P,W,code,valid⟩ := buildDisplay (I := I) (c := c) ok h arg
  have call : Procedure (fun i ↦ ((J i).package (z i) (P i) (W i)).input (I i) (c i))
      (fun i ↦ (J i).optimal (I i) (c i)) :=
    ⟨q,d,e,fun i ↦ run _ (valid i) (I i) (c i)⟩
  obtain ⟨p,s,t,answer⟩ := call.pre code
  exact hn (p,s,t) (answer (p,s,t))

end GroupOptimization.GeneralDeltaIP.Gain
