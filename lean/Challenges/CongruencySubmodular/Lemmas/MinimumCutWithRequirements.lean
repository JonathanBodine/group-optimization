module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.CutData

/-!
# Section 5. Cuts and closures
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine

/-- Lemma 5.2 (Minimum cut with inclusions, exclusions, and implications).
One directed cut represents (5.1) up to a constant on every feasible side and
separates all violations. Integral data give integral capacities. Every minimum
source side yields an optimum or certifies infeasibility. The time and register
bounds include construction, minimum cut and recovery. -/
theorem minimumCutWithRequirements :
    ∃ (p cut : Code) (c b : ℕ), ∀ (n : ℕ) (arcs : List (Cuts.Arc n)) (w : Fin n → ℚ)
      (D : Description n),
      -- The input index is positive even when n = 0. Terminals have indices n and n+1.
      let x := Value.pair (.idx (n + 2)) (.pair (Cuts.weightedGraph arcs w) D.input)
      -- The two lists count capacitated arcs and implications separately.
      let s := 2 + n + arcs.length + D.arcs.length
      let source := (Fin.last n).castSucc
      let sink := Fin.last (n + 1)
      ∃ network, Cuts.Augmented arcs D source sink network ∧
        Cuts.Represents arcs w D source network ∧
        -- Bound mathematical capacities even when their encoding uses bits.
        (∀ a ∈ network, RationalTape.ratSize a.capacity ≤ (s + x.width) ^ b) ∧
        let request := Cuts.cutRequest network source sink
        ∃ cost, Cuts.CutRun cut network source sink cost ∧
          ∀ Y, Cuts.MinimumSourceSide network source sink Y →
            WithRequests (Cuts.cutCall request cost Y) p x fun t y ↦
              t.calls = 1 ∧ t.time ≤ s ^ c ∧ t.bits ≤ (s + x.width) ^ b ∧
              let X := Cuts.restriction Y
              -- The caller must test feasibility using D. This if specifies its output.
              let answer := if X ∈ D.family then some X else none
              y = .selection answer ∧ Selection D.family (Cuts.objective arcs w) answer := by
  sorry

end GroupOptimization.CongruencySubmodular
