import GeneralDeltaChallenges.ClauseCode

/-! # Reindexing graphs and odd-walk packings by a vertex numbering -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type}

def indexGraph (L : Numbering V) (G : Graph V) : Graph (Fin L.n) :=
  ⟨fun i j ↦ G.adj (L.e i) (L.e j), fun _ _ h ↦ G.sym h⟩

def indexSet (L : Numbering V) (A : Finset V) : Finset (Fin L.n) :=
  A.map L.e.symm.toEmbedding

theorem mem_indexSet {L : Numbering V} {A : Finset V} {i : Fin L.n} :
    i ∈ indexSet L A ↔ L.e i ∈ A := by
  simp [indexSet]

theorem indexGraph_eq (L : Numbering V) (G : Graph V) :
    (Numbering.fin L.n).graph (indexGraph L G) = L.graph G := rfl

theorem indexBits (L : Numbering V) (A : Finset V) :
    (Numbering.fin L.n).bits (indexSet L A) = L.bits A := by
  simp only [Numbering.bits, Numbering.table, mem_indexSet]
  rfl

private theorem mapWalk (L : Numbering V) {G : Graph V} {B : Finset (Fin L.n)}
    {i j : Fin L.n} {b : Bool} {n : ℕ} (h : Walk (indexGraph L G) B 0 i j b n) :
    Walk G (B.map L.e.toEmbedding) 0 (L.e i) (L.e j) b n := by
  induction h with
  | nil hi => exact .nil (mem_map_of_mem _ hi)
  | @step i j k b n hi edge _ ih =>
    exact .step (y := L.e j) (mem_map_of_mem _ hi) edge ih

theorem indexPack (L : Numbering V) {G : Graph V} {A : Finset V} {r : ℕ}
    (p : Pack G A r) : Pack (indexGraph L G) (indexSet L A) r := by
  intro m B sub dis odd
  refine p (fun i ↦ (B i).map L.e.toEmbedding) ?_ ?_ ?_
  · intro i x hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    exact mem_indexSet.mp (sub i hj)
  · intro i j ne
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
    obtain ⟨v, hv, eq⟩ := mem_map.mp hj
    exact disjoint_left.mp (dis ne) hu (L.e.injective eq ▸ hv)
  · intro i
    obtain ⟨x, n, walk⟩ := odd i
    exact ⟨L.e x, n, mapWalk L walk⟩

end GroupOptimization.GeneralDeltaIP.Stable
