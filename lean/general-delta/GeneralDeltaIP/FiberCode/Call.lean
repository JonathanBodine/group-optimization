import GeneralDeltaChallenges.FiberCode
import TrimodularIP.SearchCode.Compose

/-! # Using one threshold routine on any family of calls -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

variable {Ω Ξ : Type} {J : Ω → Task} {x : Ξ → Value}

def Task.answer (J : Task) (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ) : Bool :=
  decide (J.lower I c V)

theorem Task.answer_iff (J : Task) (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ) :
    J.answer I c V = true ↔ ∀ y, J.fiber.Exact I y → V ≤ c ⬝ᵥ y := by
  exact decide_eq_true_iff

theorem DecisionCode.call (h : DecisionCode J) (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ} {V : Ξ → ℤ}
    (arg : Binary x (fun i ↦ (J (π i)).test (I i) (c i) (V i))) :
    Binary x (fun i ↦ .bit ((J (π i)).answer (I i) (c i) (V i))) := by
  obtain ⟨q,d,e,run⟩ := h
  refine arg.seq (Binary.of_runs (q := q) (d := d) (e := e) ?_)
  intro i
  obtain ⟨t,v,he,hn,ht,hb,b,hv,hc⟩ := run (π i) (I i) (c i) (V i)
  refine ⟨t,v,he,hn,ht,hb,?_⟩
  rw [hv,Task.answer]
  simp [← hc]

end GroupOptimization.GeneralDeltaIP.Gain
