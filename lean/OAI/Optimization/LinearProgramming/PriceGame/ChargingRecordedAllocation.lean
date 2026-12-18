import OAI.Optimization.LinearProgramming.PriceGame.ChargingExpertsAllocation
import OAI.Optimization.LinearProgramming.PriceGame.TrialExecutionAssembleFacts
import OAI.Optimization.LinearProgramming.PriceGame.ChargingSkeleton

/-! # Charging the exact gain carried by a completed probe event -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Charging

open Finset States.Mass TrialExecution

variable {V : Type} [Fintype V] [DecidableEq V] {N ne l : ℕ}

/-- Repackage the recorded market's maximizing answer using the original expert roster
and the actual baseline of the event. -/
abbrev recordedMarket {experts : Fin ne → Expert N} {L : Weights ne}
    {event : RoundData N ne l} {snap : MarketSnapshot N ne l} (rec : RecordedProbe experts L event snap) :
    MarketAnswer experts l snap.history L :=
  ⟨event.baseline, snap.answer.fractions, rec.balanced⟩

/-- The local-score input to the failed-node induction, specialized to the actual
finite state, roster selector, and event gain. The active type is the subtype of the
state's active set. All original tuple positions are retained when selecting a row. -/
theorem recorded_state_allocation {R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor)
    (s : States.FiniteState N l) (hlt : l < depth N) (sel : Skeleton N → Fin ne)
    {experts : Fin ne → Expert N} {L : Weights ne}
    {event : RoundData N ne l} {snap : MarketSnapshot N ne l} (rec : RecordedProbe experts L event snap)
    (hist : History N) (hsnap : snap.history = hist)
    (hsk : ∀ sk : Skeleton N, sk.positive = hidden.positive → (experts (sel sk)).skeleton = sk)
    (keeps : ∀ sk : Skeleton N, sk.positive = hidden.positive → ∀ test ∈ sk.testsAt ⟨l,event.baseline,hist⟩,
      compare (featureValue (experts (sel sk)).raw test.feature) test.threshold =
      compare (featureValue (States.priority hidden) test.feature) test.threshold) :
    ∃ A : ProbeAllocation 64 (fun i : s.active => s.surplus hidden hist event.baseline i),
      ∀ x : Fin 64 → s.active,
        probeGain A (fun i => if event.labels i = hidden.positive then 1 else -1) x =
        event.gain[sel (localSkeleton hidden.positive s.pivot hlt (fun j => x j))] := by
  subst hist
  let k : Fin (depth N) := ⟨l,hlt⟩
  let v : s.active ↪ Vertex N l := Function.Embedding.subtype _
  let sk (x : Fin 64 → s.active) := localSkeleton hidden.positive s.pivot hlt (fun j => x j)
  let choose (x : Fin 64 → s.active) := sel (sk x)
  have hlo (x) : (experts (choose x)).skeleton = tupleSkeleton k hidden.positive (fun j => v (x j)) s.pivot :=
    hsk (sk x) rfl
  have agree (x) : ∀ test ∈ (tupleSkeleton k hidden.positive (fun j => v (x j)) s.pivot).testsAt
        ⟨k,(recordedMarket rec).prices,snap.history⟩,
      compare (featureValue (experts (choose x)).raw test.feature) test.threshold =
      compare (featureValue (States.priority hidden) test.feature) test.threshold := keeps (sk x) rfl
  let raw (i : s.active) := probeSurplus (fun j => States.priority hidden (rootVertex N k j))
    event.baseline hidden.positive (historyShift hidden.positive s.pivot (States.priority hidden) snap.history) i
  have eq : raw = fun i : s.active => s.surplus hidden snap.history event.baseline i := by
    funext i
    have hs : historyShift hidden.positive s.pivot (States.priority hidden) snap.history =
        s.shift hidden snap.history := by
      unfold States.FiniteState.shift
      cases s.pivot <;> rfl
    simp only [raw, probeSurplus, hs, States.FiniteState.surplus, States.FiniteState.value, k]
  have result : ∃ A : ProbeAllocation 64 raw, ∀ x : Fin 64 → s.active,
      probeGain A (fun i => if event.labels i = hidden.positive then 1 else -1) x =
      event.gain[choose x] := by
    refine ⟨selectedMarketAllocation (k := k) (recordedMarket rec) v choose hidden.positive s.pivot
      (States.priority hidden) hlo agree, ?_⟩
    intro x
    have hgain := selectedMarket_gain (k := k) (recordedMarket rec) v choose hidden.positive s.pivot
      (States.priority hidden) hlo agree event.labels x
    refine hgain.trans ?_
    simpa only [rec.alloc_eq] using (rec.gain_eq (choose x)).symm
  rwa [eq] at result

end Charging
end PriceGame
end LinearProgramming
end Optimization
end OAI
