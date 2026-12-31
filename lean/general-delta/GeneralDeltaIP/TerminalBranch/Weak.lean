import GeneralDeltaIP.TerminalBranch.Triple
import GeneralDeltaIP.TerminalWeak.Results
import GeneralDeltaIP.TerminalTriple.Results
import GeneralDeltaIP.TerminalTriangle.Results

/-! # Induction for lists with only triple violations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem weakDraw : WeakDraw := by
  intro n assumed K _ _ _ M _ S Q t cap pub tr weak
  suffices go : ∀ r, ∀ X : Set K, rk (whole X Q) ≤ r → r ≤ n →
      Traces X Q t → Weak X Q → Drawing X Q t from
    go n S cap le_rfl tr weak
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro X le lim traces weakX
    by_cases st : Strong X Q
    · exact assumed X Q t (le.trans lim) pub traces st
    unfold Strong at st
    push Not at st
    obtain ⟨U,sub,gap,low⟩ := st
    have fail : Fails X Q U (X \ U) := ⟨sub,rfl,gap,Nat.le_of_lt_succ low⟩
    have triple := findTriple X Q U _ weakX fail
    have less : rk (whole (X \ U) Q) < r := Nat.lt_of_succ_le (triple.hyper.symm.le.trans le)
    refine triangleDraw X Q _ t triple (ih _ less _ ?_ (less.le.trans lim)
      (triangleTraces X Q _ t triple traces) (triangleWeak X Q _ triple weakX))
    rw [TriangleWeak.total triple]

end GroupOptimization.GeneralDeltaIP.Terminal
