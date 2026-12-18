import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.PackingData
import Challenges.GroupConstrainedIP.Lemmas.BallData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs NetworkOpt

variable {Γ : Type} [AddCommGroup Γ] {n e k : ℕ}

/-- Appendix F.1. An arc of the lift is an original arc and the group element at its tail. -/
def liftGraph (D : NetworkOpt.Digraph Γ n e) : GainMultidigraph (Fin n × Γ) (Fin e × Γ) Unit where
  tail a := (D.tail a.1, a.2)
  head a := (D.head a.1, a.2 + D.gain a.1)
  gain _ := ()

/-- Appendix F.1. The reference order begins at the chosen starting vertex. -/
def refIndex {D : NetworkOpt.Digraph Γ n e} (R : SimpleCycle D) (x : Fin n) :=
  (R.arcs.map D.tail).idxOf x

/-- Claim F.A. The prefix gain g_R(x) in the reference order preceding the claim. -/
def refGain {D : NetworkOpt.Digraph Γ n e} (R : SimpleCycle D) (x : Fin n) :=
  ((R.arcs.take (refIndex R x)).map D.gain).sum

/-- Claim F.A. Scan the weighted list in order and take every cycle disjoint from
those already selected. Assign each cycle to a common vertex with a selected cycle. -/
def Assignment {D : NetworkOpt.Digraph Γ n e} (U : CycleList D)
    (selected : Finset (Fin U.count)) (v : Fin U.count → Fin n) :=
  (∀ i, i ∈ selected ↔
    ∀ j ∈ selected, j < i → Disjoint (U.C i).verts (U.C j).verts) ∧
  ∀ i, v i ∈ (U.C i).verts ∧ ∃ j ∈ selected, v i ∈ (U.C j).verts

/-- Claim F.A. Vertex interval [l,u) in the linear order starting at the opening of R. -/
def refInterval {D : NetworkOpt.Digraph Γ n e} (R : SimpleCycle D) (l u : ℕ) :=
  R.verts.filter fun x ↦ l ≤ refIndex R x ∧ refIndex R x < u

/-- Claim F.A. The interval ends at the first vertex bringing the mass to J′.
The endpoint u is one past that vertex. -/
def FirstThreshold {D : NetworkOpt.Digraph Γ n e} (R : SimpleCycle D)
    (mass : Fin n → ℚ) (J' l u : ℕ) :=
  let weight := fun t ↦ ∑ x ∈ refInterval R l t, mass x
  l < u ∧ u ≤ R.arcs.length ∧ (J' : ℚ) ≤ weight u ∧ weight u ≤ J' + (1 : ℚ) ∧
    ∀ t, l ≤ t → t < u → weight t < (J' : ℚ)

/-- Claim F.A. A heavy member R of the greedy sublist receives at most one unit
per vertex. Cut (κ+1)J intervals from the beginning of R, then select one full
batch of J consecutive intervals. The assignment determines the lift's starts. -/
def Batch (P : PricedGraph Γ n e) (R : SimpleCycle P.D) (a : ℚ) (m κ : ℕ)
    (B : Fin (batchSize m κ) → Finset (Fin n)) (U : CycleList P.D)
    (v : Fin U.count → Fin n) :=
  let J := batchSize m κ
  let J' := batchMass m κ
  let mass := fun x ↦ ∑ i with v i = x, U.mass.val i
  Light P ⊥ a (Ξ₂ m κ) U ∧
  (∃ selected, Assignment U selected v ∧ selected.card ≤ κ ∧ ∃ i ∈ selected, U.C i = R) ∧
  (∀ x, mass x ≤ 1) ∧ (((κ+1)*J*(J'+1) : ℕ) : ℚ) < ∑ x ∈ R.verts, mass x ∧
  ∃ (cut : ℕ → ℕ) (b : ℕ), cut 0 = 0 ∧ b ≤ κ ∧
    (∀ i < (κ+1)*J, FirstThreshold R mass J' (cut i) (cut (i+1))) ∧
    ∀ i, B i = refInterval R (cut (b*J+i.val)) (cut (b*J+i.val+1))

/-- Claim F.A. Supply the priced graph, threshold a, reference cycle, batch intervals,
weighted cycles and assigned vertex of each cycle, in that order. -/
def batchInput {m κ : ℕ} (g : Fin k ≃ Γ) (P : PricedGraph Γ n e)
    (R : SimpleCycle P.D) (a : Fractions 1) (B : Fin (batchSize m κ) → Finset (Fin n))
    (U : CycleList P.D) (v : Fin U.count → Fin n) : Value :=
  .pair (.pricedGraph g P) (.pair (.fractions a) (.pair
    (.ofList (fun j ↦ .idx j.val) R.arcs) (.pair
      (.vec (batchSize m κ) fun i ↦ .mask (B i))
      (.pair (cyclesInput U) (.vec U.count fun i ↦ .idx (v i).val)))))

/-- Claim F.A. A lifted arc records the original arc and its starting group element.
Each path lists these arcs in traversal order. -/
def liftedPathOutput {D : NetworkOpt.Digraph Γ n e} {r : ℕ}
    (g : Fin k ≃ Γ) (L : ArcLinkage (liftGraph D) r) : Value :=
  .vec r fun i ↦ .ofList (fun a ↦ .pair (.idx a.1.val) (.groupIndex g a.2)) (L.path i).arcs

/-- Claim F.A (Disjoint paths for a batch). In the proof of Lemma 8.2, given the quotient
graph, weighted cycle list, assigned vertices, reference cycle and selected batch intervals,
find J disjoint lifted paths of total cost at most 2Ja. Each ends no later than its start
on the batch. -/
theorem disjointPathsForBatch :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m κ : ℕ, 2 ≤ m → Wall.PackingGainsAfterDeletion.{0,0,0} m κ →
      let d := time (m,κ)
      let b := bits (m,κ)
      ∀ (Γ : Type) [AddCommGroup Γ] {n e k : ℕ} (g : Fin k ≃ Γ) (P : PricedGraph Γ n e)
        (R : SimpleCycle P.D) (a : Fractions 1) B U v, k ≤ m → 0 ≤ P.price.val → 0 < a.val 0 →
        Batch P R (a.val 0) m κ B U v →
        let data := batchInput (m := m) (κ := κ) g P R a B U v
        Runs q d b (n+e+U.count) (packingInput m κ data) fun out ↦
          ∃ L : ArcLinkage (liftGraph P.D) (batchSize m κ),
            out = liftedPathOutput g L ∧
            (∑ i, ((L.path i).arcs.map fun a ↦ P.price.val a.1).sum) ≤
              2 * (batchSize m κ : ℚ) * a.val 0 ∧
            ∀ i, let u := (L.path i).start
                 let v := (L.path i).finish
                 (∃ j, u.1 ∈ B j) ∧ (∃ j, v.1 ∈ B j) ∧ refIndex R v.1 ≤ refIndex R u.1 ∧
                 u.2 = refGain R u.1 ∧ v.2 ≠ refGain R v.1 := by
  sorry

/-- Claim F.B. Read an opened cycle from left to right. If the next arc would
exceed δ, discard it and start the next piece empty. In particular this removes
all extra arcs of length one. The initial piece is empty as well. -/
def cutPieces {f : ℕ} (w : Vec ℚ f) (piece : List (Fin f)) :
    List (Fin f) → List (List (Fin f))
  | [] => [piece]
  | i :: rest =>
    if (piece.map w).sum + w i ≤ δ then cutPieces w (piece ++ [i]) rest
    else piece :: cutPieces w [] rest

/-- Claim F.B (Covering one piece). Under the hypotheses of Lemma 9.5 open each given
simple cycle at its start. On each resulting piece, at most 2m pairs satisfying (i)
cover all but at most 2m occurrences as in (ii), with both radii δ. Fits identifies
each surviving arc with an original arc of the same endpoints and length. -/
theorem coveringOnePiece :
    ∀ (m n e : ℕ) (Θ : ℚ) (D : NetworkOpt.Digraph Unit n e) (d : Vec ℚ e) I,
      1 ≤ m → 0 ≤ Θ → 0 ≤ d → FewDisjoint (n := n) m I →
      ∀ (f : ℕ) (A : NetworkOpt.Digraph Unit n f) (w : Vec ℚ f) (cs : List (SimpleCycle A)),
        Fits D d A w → cs.length ≤ m → ((cs.flatMap fun C ↦ C.arcs).map w).sum ≤ Θ →
        ∀ C ∈ cs, ∀ piece ∈ cutPieces w [] C.arcs,
          ∃ ps : List (BallPair n), ps.length ≤ 2*m ∧
            (∀ p ∈ ps, GoodPair D d I p ∧ p.plus = δ ∧ p.minus = δ) ∧
            exceptions D d ps (piece.map fun i ↦ ⟨A.tail i, A.head i, w i⟩) ≤ 2*m := by
  sorry

end GroupOptimization.GroupConstrainedIP
