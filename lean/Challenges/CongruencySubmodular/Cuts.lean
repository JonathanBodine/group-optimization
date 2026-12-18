module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.CutData

/-!
# Corollary 1.3. Congruence-constrained cuts and closures
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine

namespace Cuts

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

/-- Corollary 1.3. Membership conditions, the prescribed label, and the optional
requirement that the side be nonempty and proper. -/
def sides [DecidableEq G] (D : Description n) (labels : Fin n → G) (r : G) (proper : Bool) :=
  (fiber D.family labels r).filter fun X ↦ proper = true → X.Nonempty ∧ X ≠ Finset.univ

/-- Corollary 1.3. The search sees labels, target, membership requirements and the
nonempty proper side flag. Only the cut reduction receives the weighted graph. -/
def searchInput (e : Fin (Fintype.card G) ≃ G) (labels : Fin n → G) (r : G)
    (D : Description n) (proper : Bool) : Value :=
  let groupData := Value.pair (.fixedTable e) (.labels e labels)
  .pair (.pair groupData (.groupIndex e r)) (.pair D.input (.bit proper))

/-- Corollary 1.3. The two components of the input are the weighted graph and the
data for the search. -/
def input (e : Fin (Fintype.card G) ≃ G) (arcs : List (Arc n)) (w : Fin n → ℚ)
    (labels : Fin n → G) (r : G) (D : Description n) (proper : Bool) : Value :=
  .pair (weightedGraph arcs w) (searchInput e labels r D proper)

/-- Corollary 1.3, proof in Section 5. The search may add inclusions and exclusions
for enumeration or to force a pair of distinct vertices in and out. -/
def Strengthens (D E : Description n) : Prop :=
  D.required ⊆ E.required ∧ D.excluded ⊆ E.excluded ∧ E.arcs = D.arcs

/-- Corollary 1.3. Recover the restriction and its exact value, or an
empty vector if the minimum side violates the requirements. This specifies the
output that the reduction must compute from the graph, requirements and side. -/
def recovered (arcs : List (Arc n)) (w : Fin n → ℚ) (E : Description n)
    (Y : Finset (Fin (n + 2))) : Value :=
  let X := restriction Y
  .minimumReply (if X ∈ E.family then some (X, objective arcs w X) else none)

/-- Corollary 1.3. One request of the search for a minimizer without the congruence. On the
weighted graph and strengthened description, the reduction builds the network
of Lemma 5.2 and recovers a reply for every minimum source side. The last
existential ranges over all such runs under the outer `WithRequests`. -/
def minimumCut (reduce cut : Code) (arcs : List (Arc n)) (w : Fin n → ℚ)
    (D : Description n) (q : Value) (charge : Cost) (reply : Value) : Prop :=
  let graphData := weightedGraph arcs w
  let source := (Fin.last n).castSucc
  let sink := Fin.last (n + 1)
  ∃ E, Strengthens D E ∧ q = E.input ∧
    ∃ network, Augmented arcs E source sink network ∧ Represents arcs w E source network ∧
      ∃ cost, CutRun cut network source sink cost ∧
        let request := cutRequest network source sink
        let run := fun Y : Finset (Fin (n + 2)) ↦
          WithRequests (cutCall request cost Y) reduce (.pair graphData q)
        -- Require total recovery before selecting a reply. No tie may be discarded.
        (∀ Y, MinimumSourceSide network source sink Y →
          run Y fun t z ↦ t.calls = 1 ∧ z = recovered arcs w E Y) ∧
        -- Charge pairing the saved graph with q and the entire run for this side.
        ∃ Y, MinimumSourceSide network source sink Y ∧
          run Y fun t z ↦ charge = (Cost.formPair graphData q).join t ∧ reply = z

end Cuts

/-- Corollary 1.3 (Congruence-constrained cuts and closures). For fixed G, minimize
outgoing capacity minus vertex weight at a prescribed label in deterministic strongly
polynomial time, with optional inclusions, exclusions, implications and a nonempty
proper side requirement. The search learns costs only through directed
minimum cuts without the congruence and works for every choice of minimum source sides. -/
theorem cuts (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : Fin (Fintype.card G) ≃ G) :
    ∃ (search reduce cut : Code) (c b : ℕ), ∀ (n : ℕ) (arcs : List (Cuts.Arc n)) (w : Fin n → ℚ)
      (labels : Fin n → G) (r : G) (D : Description n) (proper : Bool),
      let x := Cuts.input e arcs w labels r D proper
      let data := Cuts.searchInput e labels r D proper
      -- Charge both input projections. Each call pays for construction, cut and recovery.
      let split := (Cost.step x (Cuts.weightedGraph arcs w)).join (.step x data)
      let s := 2 + n + arcs.length + D.arcs.length
      WithRequests (Cuts.minimumCut reduce cut arcs w D) search data fun t y ↦
        let total := split.join t
        let feasible := Cuts.sides D labels r proper
        total.time ≤ s ^ c ∧ total.bits ≤ (s + x.width) ^ b ∧
        -- The search can settle an empty or singleton feasible family without a call.
        (1 < feasible.card → 0 < total.calls) ∧
        ∃ X, y = .selection X ∧ Selection feasible (Cuts.objective arcs w) X := by
  sorry

end GroupOptimization.CongruencySubmodular
