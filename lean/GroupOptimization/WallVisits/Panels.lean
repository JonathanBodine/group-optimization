module

public import GroupOptimization.WallVisits.Batches
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# Clusters from a greedy assignment

For each possible pair of input and output lines, use the selected
batch paths between their first visits to those lines. The panel
lemma allows the selection to depend on both ends.
-/

noncomputable section

namespace GroupOptimization.WallBridge.Visits.Arrangement

open DirectedPaths FenceTraversals

variable {V : Type*} [DecidableEq V] {D : Digraph V} {s l : ℕ}
    (A : Arrangement D s l)

@[expose] public def origin (i : Fin l) (t : Fin (batch s l)) (j : Fin (lines s l)) :
    Ends (A.walk i t) {v | v ∈ (A.L.paths j).verts} := by
  apply Classical.choice
  apply extremes
  obtain ⟨x,hx,ht⟩ := A.ordered.1 j (slot i t)
  exact ⟨x,ht,hx⟩

@[expose] public def time (i : Fin l) (t : Fin (batch s l)) (j : Fin (lines s l)) :=
  rank (A.walk i t) (A.origin i t j).low

public theorem visit (i : Fin l) (t : Fin (batch s l)) (j : Fin (lines s l)) :
    (A.origin i t j).low ∈ A.seg i j :=
  A.restrict (.inl ⟨t,(A.origin i t j).left⟩) (A.origin i t j).first

public theorem traverse (i : Fin l) (t : Fin (batch s l)) (j k : Fin (lines s l))
    (h : A.time i t j ≤ A.time i t k) :
    Through A.host (A.seg i j ∪ {v | v ∈ (A.walk i t).verts} ∪ A.seg i k)
      (A.cut i j).low (A.cut i k).high := by
  have hj := A.visit i t j
  have hk := A.visit i t k
  refine Through.trans (y := (A.origin i t j).low) ?_ ?_
  · apply along A.L le_sup_left j (A.cut i j).left hj.1 hj.2.1
    exact fun _ hv h₁ h₂ ↦ .inl (.inl ⟨hv,h₁,h₂.trans hj.2.2⟩)
  refine Through.trans (y := (A.origin i t k).low) ?_ ?_
  · apply along A.T le_sup_right (slot i t) (A.origin i t j).left (A.origin i t k).left h
    exact fun _ hv _ _ ↦ .inl (.inr hv)
  apply along A.L le_sup_left k hk.1 (A.cut i k).right hk.2.2
  exact fun _ hv h₁ h₂ ↦ .inr ⟨hv,hk.2.1.trans h₁,h₂⟩

public structure Assignment where
  e : Fin (l+1) → Fin s → Fin (lines s l)
  distinct : ∀ i j a b, e i a = e j b → i = j ∧ a = b
  witnesses : ∀ (i : Fin l) (a b : Fin s), ∃ pick : Fin s ↪ Fin (batch s l),
    ∀ t, A.time i (pick t) (e i.castSucc a) ≤ A.time i (pick t) (e i.succ b)

public theorem assigned (hs : 1 ≤ s) (hl : 2 ≤ l) : Nonempty A.Assignment := by
  obtain ⟨e,h,h'⟩ := assign hs hl A.time
  exact ⟨⟨e,h,h'⟩⟩

namespace Assignment

variable {A} (F : A.Assignment)

public theorem line_eq {i j : Fin (l+1)} {a b : Fin s} {v : V}
    (h : v ∈ (A.L.paths (F.e i a)).verts) (g : v ∈ (A.L.paths (F.e j b)).verts) :
    i = j ∧ a = b :=
  F.distinct _ _ _ _ (unique_row A.L h g)

public theorem same_line {i j : Fin (l+1)} {a b : Fin s} {x y : V}
    (h : x ∈ (A.L.paths (F.e i a)).verts) (g : y ∈ (A.L.paths (F.e j b)).verts)
    (e : x = y) : i = j ∧ a = b := F.line_eq h (e.symm ▸ g)

@[expose] public def panel (i : Fin l) : Panel A.host s where
  area := A.block i
  src := ⟨fun a ↦ (A.cut i (F.e i.castSucc a)).low,fun a b e ↦
    (F.same_line (A.cut i (F.e i.castSucc a)).left (A.cut i (F.e i.castSucc b)).left e).2⟩
  dst := ⟨fun b ↦ (A.cut i (F.e i.succ b)).high,fun a b e ↦
    (F.same_line (A.cut i (F.e i.succ a)).right (A.cut i (F.e i.succ b)).right e).2⟩
  entering a := A.seg i (F.e i.castSucc a)
  leaving b := A.seg i (F.e i.succ b)
  left _ _ h := .inr ⟨_,h⟩
  right _ _ h := .inr ⟨_,h⟩
  first _ := A.low_mem _ _
  last _ := A.high_mem _ _
  diff a b h := by
    have ht := F.same_line (A.cut i (F.e i.castSucc a)).left (A.cut i (F.e i.succ b)).right h
    exact Fin.castSucc_lt_succ.ne ht.1
  disjointIn _ _ h := Set.disjoint_left.mpr (fun _ h₁ h₂ ↦ h (F.line_eq h₁.1 h₂.1).2)
  disjointOut _ _ h := Set.disjoint_left.mpr (fun _ h₁ h₂ ↦ h (F.line_eq h₁.1 h₂.1).2)
  crossing a b := by
    obtain ⟨p,hp⟩ := F.witnesses i a b
    refine ⟨fun t ↦ {v | v ∈ (A.walk i (p t)).verts},fun _ _ h ↦ .inl ⟨_,h⟩,?_,
      fun t ↦ A.traverse _ _ _ _ (hp t)⟩
    exact fun _ _ h ↦ Set.disjoint_left.mpr fun _ ha hb ↦
      h (p.injective (unique (unique_row A.T ha hb)).2)

end Assignment
end GroupOptimization.WallBridge.Visits.Arrangement
