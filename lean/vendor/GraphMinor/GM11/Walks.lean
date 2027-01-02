-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM11.Defs

/-!
# Walks, paths and circuits of drawings

Graph Minors XI uses freely the elementary facts about walks, paths and circuits of a drawing. This
file proves those we need:

- a subdrawing is determined by its vertices and edges (`Drawing.ext_of_V_E`), and the point set
  of a drawing is the union of its vertices and the closures of its edges (`Drawing.U_eq`);
- a subdrawing has the same links as the drawing (`Drawing.isLink_iff_of_isSubdrawing`), so walks
  pass to subdrawings (`GraphWalk.exists_transfer`);
- splitting a walk at a vertex, and rotating a closed walk;
- two internally disjoint paths with the same ends form a circuit (`Drawing.isCircuit_sup`), and
  two vertices split a circuit into two such paths (`Drawing.IsCircuit.exists_two_paths`).
-/

public section

namespace GraphMinor.Surface

open Set Topology Graph

universe u

variable {S : Type u} [TopologicalSpace S]

namespace GraphWalk

variable {α : Type u} {β : Type*} {G G' : Graph α β}

@[simp] theorem support_nil {v : α} (h : v ∈ V(G)) : (GraphWalk.nil h).support = [v] := rfl
@[simp] theorem edges_nil {v : α} (h : v ∈ V(G)) : (GraphWalk.nil h).edges = [] := rfl
@[simp] theorem support_cons {u v w : α} {e : β} (h : G.IsLink e u v) (r : GraphWalk G v w) :
    (GraphWalk.cons h r).support = u :: r.support := rfl
@[simp] theorem edges_cons {u v w : α} {e : β} (h : G.IsLink e u v) (r : GraphWalk G v w) :
    (GraphWalk.cons h r).edges = e :: r.edges := rfl
@[simp] theorem length_cons {u v w : α} {e : β} (h : G.IsLink e u v) (r : GraphWalk G v w) :
    (GraphWalk.cons h r).length = r.length + 1 := by
  simp [length]

theorem start_mem_support {u v : α} (W : GraphWalk G u v) : u ∈ W.support := by
  cases W <;> simp

theorem end_mem_support {u v : α} (W : GraphWalk G u v) : v ∈ W.support := by
  induction W with
  | nil h => simp
  | cons h r ih => simp [ih]

theorem support_eq_cons {u v : α} (W : GraphWalk G u v) : W.support = u :: W.support.tail := by
  cases W <;> simp

theorem mem_vertexSet_of_mem_support {u v : α} (W : GraphWalk G u v) {x : α}
    (hx : x ∈ W.support) : x ∈ V(G) := by
  induction W with
  | nil h =>
    simp only [support_nil, List.mem_singleton] at hx
    exact hx ▸ h
  | cons h r ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.left_mem
    · exact ih hx

theorem support_append {u v w : α} (W : GraphWalk G u v) (W' : GraphWalk G v w) :
    (W.append W').support = W.support ++ W'.support.tail := by
  induction W with
  | nil h =>
    change W'.support = _
    exact W'.support_eq_cons
  | cons h r ih => simp [append, ih]

theorem edges_append {u v w : α} (W : GraphWalk G u v) (W' : GraphWalk G v w) :
    (W.append W').edges = W.edges ++ W'.edges := by
  induction W with
  | nil h => rfl
  | cons h r ih => simp [append, ih]

theorem mem_support_append {u v w x : α} (W : GraphWalk G u v) (W' : GraphWalk G v w) :
    x ∈ (W.append W').support ↔ x ∈ W.support ∨ x ∈ W'.support := by
  rw [support_append, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  · rintro (h | h)
    · exact Or.inl h
    · rw [W'.support_eq_cons] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl W.end_mem_support
      · exact Or.inr h

theorem support_reverse {u v : α} (W : GraphWalk G u v) : W.reverse.support = W.support.reverse := by
  induction W with
  | nil h => rfl
  | cons h r ih => simp [reverse, support_append, ih]

theorem edges_reverse {u v : α} (W : GraphWalk G u v) : W.reverse.edges = W.edges.reverse := by
  induction W with
  | nil h => rfl
  | cons h r ih => simp [reverse, edges_append, ih]

/-- A walk can be split at any of its vertices. -/
theorem exists_append_of_mem {u v x : α} (W : GraphWalk G u v) (hx : x ∈ W.support) :
    ∃ (W₁ : GraphWalk G u x) (W₂ : GraphWalk G x v), W = W₁.append W₂ := by
  induction W with
  | nil h =>
    simp only [support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil h, .nil h, rfl⟩
  | cons h r ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨.nil h.left_mem, .cons h r, rfl⟩
    · obtain ⟨W₁, W₂, rfl⟩ := ih hx
      exact ⟨.cons h W₁, W₂, rfl⟩

/-- The ends of an edge of a walk are vertices of the walk. -/
theorem left_mem_support_of_mem_edges {u v : α} (W : GraphWalk G u v) {e : β} (he : e ∈ W.edges)
    {x y : α} (hl : G.IsLink e x y) : x ∈ W.support := by
  induction W with
  | nil h => simp at he
  | cons h r ih =>
    rcases List.mem_cons.mp he with rfl | he
    · rcases hl.left_eq_or_eq h with rfl | rfl
      · simp
      · simp [r.start_mem_support]
    · simp [ih he]

theorem IsSimple.of_cons {u v w : α} {e : β} {h : G.IsLink e u v} {r : GraphWalk G v w}
    (hW : (GraphWalk.cons h r).IsSimple) : r.IsSimple :=
  (List.nodup_cons.mp hW).2

theorem IsSimple.edges_nodup {u v : α} {W : GraphWalk G u v} (hW : W.IsSimple) : W.edges.Nodup := by
  induction W with
  | nil h => simp
  | cons h r ih =>
    refine List.nodup_cons.mpr ⟨fun he => ?_, ih hW.of_cons⟩
    exact (List.nodup_cons.mp hW).1 (r.left_mem_support_of_mem_edges he h)

theorem IsSimple.reverse {u v : α} {W : GraphWalk G u v} (hW : W.IsSimple) : W.reverse.IsSimple := by
  unfold GraphWalk.IsSimple at *
  rw [support_reverse]
  exact List.nodup_reverse.mpr hW

/-- A simple walk with equal ends has length zero. -/
theorem IsSimple.length_eq_zero {u : α} {W : GraphWalk G u u} (hW : W.IsSimple) : W.length = 0 := by
  cases W with
  | nil h => rfl
  | cons h r => exact absurd r.end_mem_support (List.nodup_cons.mp hW).1

/-- Walks pass to a graph that has the links used by the walk. -/
theorem exists_transfer {u v : α} (W : GraphWalk G u v)
    (hl : ∀ e x y, e ∈ W.edges → G.IsLink e x y → G'.IsLink e x y)
    (hV : ∀ x ∈ W.support, x ∈ V(G')) :
    ∃ W' : GraphWalk G' u v, W'.support = W.support ∧ W'.edges = W.edges := by
  induction W with
  | nil h => exact ⟨.nil (hV _ (by simp)), rfl, rfl⟩
  | cons h r ih =>
    obtain ⟨W', hs, he⟩ := ih (fun e x y he hxy => hl e x y (by simp [he]) hxy)
      (fun x hx => hV x (by simp [hx]))
    exact ⟨.cons (hl _ _ _ (by simp) h) W', by simp [hs], by simp [he]⟩

end GraphWalk

namespace Drawing

variable (Γ : Drawing S)

variable {Γ}

/-- An edge of a subdrawing has the same ends in the subdrawing as in the drawing. -/
theorem IsSubdrawing.closure_inter_V {Γ₁ Γ₂ : Drawing S} (h : Γ₁.IsSubdrawing Γ₂) {e : Set S}
    (he : e ∈ Γ₁.E) : closure e ∩ Γ₁.V = closure e ∩ Γ₂.V := by
  have h₁ := Γ₁.closure_diff_V he
  have h₂ := Γ₂.closure_diff_V (h.2 he)
  ext x
  constructor
  · rintro ⟨hx, hxV⟩
    exact ⟨hx, h.1 hxV⟩
  · rintro ⟨hx, hxV⟩
    refine ⟨hx, ?_⟩
    by_contra hx₁
    have : x ∈ e := by rw [← h₁]; exact ⟨hx, hx₁⟩
    exact (by rw [← h₂] at this; exact this.2 : x ∉ Γ₂.V) hxV

theorem IsSubdrawing.isLink_iff {Γ₁ Γ₂ : Drawing S} (h : Γ₁.IsSubdrawing Γ₂) {e : Set S}
    (he : e ∈ Γ₁.E) {x y : S} : Γ₁.toGraph.IsLink e x y ↔ Γ₂.toGraph.IsLink e x y := by
  constructor
  · rintro ⟨_, hx, hy, hc⟩
    exact ⟨h.2 he, h.1 hx, h.1 hy, by rw [← h.closure_inter_V he, hc]⟩
  · rintro ⟨_, _, _, hc⟩
    have hc' : closure e ∩ Γ₁.V = {x, y} := by rw [h.closure_inter_V he, hc]
    have hx : x ∈ closure e ∩ Γ₁.V := by rw [hc']; simp
    have hy : y ∈ closure e ∩ Γ₁.V := by rw [hc']; simp
    exact ⟨he, hx.2, hy.2, hc'⟩


end Drawing

end GraphMinor.Surface


