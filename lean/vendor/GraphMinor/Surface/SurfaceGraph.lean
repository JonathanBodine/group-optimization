-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.ArcTools

/-!
# Finite graphs in a space

`IsGraph V E` says that `E` is a finite set of arcs with ends in the finite set `V`, that meet only in `V`. We add
points (`IsGraph.add_point`), arcs and whole curves (`IsGraph.add_curve`), as long as the new curve meets the old graph
in a finite way. An `O`-arc in the graph contains or misses the open part of each edge (`IsGraph.edge_or`).
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology

universe u

local notation "𝕀" => unitInterval

variable {X : Type u} [TopologicalSpace X]

theorem IsLineWithEnds.left_mem {L : Set X} {u v : X} (h : IsLineWithEnds L u v) : u ∈ L := by
  obtain ⟨f, h0, -⟩ := h
  exact h0 ▸ (f 0).2

theorem IsLineWithEnds.right_mem {L : Set X} {u v : X} (h : IsLineWithEnds L u v) : v ∈ L := by
  obtain ⟨f, -, h1⟩ := h
  exact h1 ▸ (f 1).2

theorem IsLineWithEnds.isCompact {L : Set X} {u v : X} (h : IsLineWithEnds L u v) : IsCompact L := by
  obtain ⟨f, -, -⟩ := h
  have : L = range fun t => (f t).1 := by
    ext x
    constructor
    · intro hx
      exact ⟨f.symm ⟨x, hx⟩, by simp⟩
    · rintro ⟨t, rfl⟩
      exact (f t).2
  rw [this]
  exact isCompact_range (continuous_subtype_val.comp f.continuous)

/-- The carrier of a graph. -/
def gr (V : Set X) (E : Set (Set X)) : Set X := V ∪ ⋃₀ E

/-- `E` is a finite set of arcs with ends in the finite set `V`, that meet only in `V`. -/
structure IsGraph (V : Set X) (E : Set (Set X)) : Prop where
  fin : V.Finite
  fine : E.Finite
  edge : ∀ e ∈ E, ∃ u v, u ≠ v ∧ IsLineWithEnds e u v ∧ e ∩ V = {u, v}
  disj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e ∩ f ⊆ V

theorem isGraph_empty : IsGraph (∅ : Set X) ∅ := ⟨finite_empty, finite_empty, by simp, by simp⟩

theorem IsGraph.isClosed_gr [T2Space X] {V : Set X} {E : Set (Set X)} (h : IsGraph V E) : IsClosed (gr V E) := by
  refine h.fin.isClosed.union (h.fine.isClosed_sUnion fun e he => ?_)
  obtain ⟨u, v, -, hl, -⟩ := h.edge e he
  exact hl.isCompact.isClosed

/-- Adding an arc whose ends are vertices and which misses the rest of the graph. -/
theorem IsGraph.add_arc {V : Set X} {E : Set (Set X)} (h : IsGraph V E) {A : Set X} {p q : X} (hpq : p ≠ q)
    (hl : IsLineWithEnds A p q) (hp : p ∈ V) (hq : q ∈ V) (hA : A ∩ gr V E = {p, q}) :
    IsGraph V (insert A E) ∧ gr V (insert A E) = gr V E ∪ A := by
  have hsub : ∀ f ∈ E, A ∩ f ⊆ V := fun f hf y hy => by
    have : y ∈ A ∩ gr V E := ⟨hy.1, .inr ⟨f, hf, hy.2⟩⟩
    rw [hA] at this
    rcases this with rfl | rfl
    · exact hp
    · exact hq
  refine ⟨⟨h.fin, h.fine.insert _, ?_, ?_⟩, ?_⟩
  · rintro f (rfl | hf)
    · refine ⟨p, q, hpq, hl, ?_⟩
      ext y
      constructor
      · rintro ⟨h1, h2⟩
        rw [← hA]
        exact ⟨h1, .inl h2⟩
      · rintro (rfl | rfl)
        · exact ⟨hl.left_mem, hp⟩
        · exact ⟨hl.right_mem, hq⟩
    · exact h.edge f hf
  · rintro f (rfl | hf) g (rfl | hg) hne
    · exact absurd rfl hne
    · exact hsub g hg
    · exact (inter_comm _ _).subset.trans (hsub f hf)
    · exact h.disj f hf g hg hne
  · ext y
    simp only [gr, mem_union, mem_sUnion, mem_insert_iff]
    constructor
    · rintro (hy | ⟨f, rfl | hf, hy⟩)
      · exact .inl (.inl hy)
      · exact .inr hy
      · exact .inl (.inr ⟨f, hf, hy⟩)
    · rintro ((hy | ⟨f, hf, hy⟩) | hy)
      · exact .inl hy
      · exact .inr ⟨f, .inr hf, hy⟩
      · exact .inr ⟨A, .inl rfl, hy⟩

theorem IsTwoArcs.inter {a b : 𝕀 → X} (h : IsTwoArcs a b) : range a ∩ range b = {a 0, a 1} := by
  ext y
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases h.meet s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨0, h.zero⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨1, h.one⟩⟩

end GraphMinor.Surface
