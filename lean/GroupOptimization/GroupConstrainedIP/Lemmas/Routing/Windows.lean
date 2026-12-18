import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Bands

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

/-- Section 7.3. Switching by a potential retains the arc set. -/
def switched (D : GainMultidigraph V E G) (φ : V → G) (a : E) :=
  D.gain a + φ (D.tail a) - φ (D.head a)

/-- Section 7.2. Index a cyclic interval by an offset and its length. -/
def atOffset {l : ℕ} (i : Fin l) (j : ℕ) : Fin l :=
  (⇑(finRotate l))^[j] i

/-- Section 7.2. The interval [a,b) contains clusters a through b−1. Its internal joining
paths start at a through b−2. The linkage out of b−1 is excluded, even for a full turn. -/
def intervalRegion {D : GainMultidigraph V E G} {w l : ℕ} (C : WellLinkedCycle D w l)
    (i : Fin l) (a b : ℕ) :=
  C.region (atOffset i '' Set.Ico a b) (atOffset i '' Set.Ico a (b-1))

/-- Lemma 7.4. A linkage with cycles restricted to the middle interval, after switching. -/
def Routed (D : GainMultidigraph V E G) (R : Region V E) (φ : V → G)
    (A B : Finset V) (g : G) :=
  ∃ F : PathCycleFamily D A.card,
    let L := F.linkage
    let P := F.packing
    L.starts = A ∧ L.ends = B ∧ (track L).inside R ∧
    (∀ C ∈ P.cycles, ∀ a ∈ C.arcs, a ∈ R.edges) ∧
    (∑ i, ((L.path i).arcs.map (switched D φ)).sum) + P.totalGain = g

end GroupOptimization.GroupConstrainedIP
