import GeneralDeltaChallenges.FiberPricing
import GeneralDeltaIP.Cutting.Results
import GeneralDeltaIP.Threshold.Results
import GeneralDeltaIP.Pinning.Results
import GeneralDeltaIP.ValueSearch.Results

/-! # Pricing the exact gain fiber with bounded oracle calls -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]
  (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ)

/-- Recovery can be reused with any threshold implementation. -/
theorem recover_correct (f : Box N → ℤ → Bool)
    (hf : ∀ J V, f J V = true ↔ ∀ x, P.Exact J x → V ≤ c ⬝ᵥ x) :
    P.Optimal c I (recover c f I).1 ∧
      (recover c f I).2.length ≤ (2 * (norm c).natAbs).size + N + 2 := by
  obtain ⟨hlen,hnone,hval⟩ := valueSearch P I c (f I) (hf I)
  unfold recover
  dsimp only
  cases hv : (bestRun (f I) c).1 with
  | none =>
    refine ⟨hnone.mp hv,?_⟩
    simp only [List.length_map]
    omega
  | some v =>
    obtain ⟨hl,hu⟩ := hval v hv
    obtain ⟨hcount,_,_,hopt⟩ :=
      pinning P I c v (fun J ↦ f J (v+1)) fun J ↦ hf J (v+1)
    obtain ⟨x,hx,ha,_,hb⟩ := hopt hl hu
    unfold pin at hx
    dsimp only
    rw [hx]
    refine ⟨⟨ha,hb⟩,?_⟩
    rw [List.length_append,List.length_map,List.length_map]
    omega

theorem fiberPricing : FiberPricing := by
  intro N h r G _ _ P I c M B d O hB hd hw hs hg ho f result
  let S := modulus r (Fintype.card G) B d
  have ht : P.ThresholdAt S := by
    cases r with
    | zero => exact P.no_gains _
    | succ r => exact threshold P B d hB hd (Nat.succ_pos _) hs hg
  have run (J : Box N) (V : ℤ) :
      (O J V).run P c V ((2*N*M+1)^r + 1) [] = some (f J V) ∧
        (f J V = true ↔ ∀ x, P.Exact J x → V ≤ c ⬝ᵥ x) := by
    obtain ⟨b,hb,hv⟩ := cutting P J S M c V (O J V) ht hw (ho J V)
    simp only [f,decideAt,hb,Option.getD_some]
    exact ⟨trivial,hv⟩
  have h := recover_correct P I c f (fun J V ↦ (run J V).2)
  exact ⟨h.1,h.2,fun q _ ↦ run q.1 q.2⟩

end GroupOptimization.GeneralDeltaIP.Gain
