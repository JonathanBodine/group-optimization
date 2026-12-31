import GeneralDeltaIP.FiberCode.Iterate

/-! # Iterating a relational binary algorithm on encoded states -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupConstrainedIP GroupConstrainedIP.Certificates GroupSFM.Machine
open TrimodularIP.Margin TrimodularIP.RepresentativeCode

theorem iterate {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {X : Ω → ℕ → Type}
    {enc : ∀ i k, X i k → Value} {init : ∀ i, X i 0}
    (count : Binary src (fun i ↦ .idx (n i))) (start : Binary src (fun i ↦ enc i 0 (init i)))
    (store : Time (fun i : States n X ↦ size (src i.1.1))
      (fun i ↦ size (enc i.1.1 i.1.2.val i.2)))
    (body : ∀ {Ξ : Type} {y : Ξ → Value} (p : Ξ → Ω) (k : Ξ → ℕ) (x : ∀ i, X (p i) (k i)),
      (∀ i, k i < n (p i)) → Binary y (fun i ↦ src (p i)) → Binary y (fun i ↦ .idx (k i)) →
      Binary y (fun i ↦ enc (p i) (k i) (x i)) →
      ∃ z : ∀ i, X (p i) (k i+1), Binary y (fun i ↦ enc (p i) (k i+1) (z i))) :
    ∃ z : ∀ i, X i (n i), Binary src (fun i ↦ enc i (n i) (z i)) := by
  refine Gain.binaryIterate (enc := enc) (init := init) count start store ?_
  have arg := Binary.arg (fun i : States n X ↦ src i.1.1)
    (fun i ↦ .pair (.idx i.1.2.val) (enc i.1.1 i.1.2.val i.2))
  exact body (fun i : States n X ↦ i.1.1) (fun i ↦ i.1.2.val) (fun i ↦ i.2)
    (fun i ↦ i.1.2.isLt) arg.fst arg.snd.fst arg.snd.snd

end GroupOptimization.GeneralDeltaIP.RecoverRegular
