module

public import GroupOptimization.WallBlocks.Opposite
public import GroupOptimization.WallSweep.Main
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# Paths through all clusters

The path of sets is normalized as in the setup of Claim C.C. Any
linkage going from the first inputs to the last outputs in its graph
visits every cluster input layer in the prescribed direction.
-/

namespace GroupOptimization.WallBridge.Lines

open DirectedPaths OrderedReturns FenceTraversals Blocks Finset

variable {V : Type*} [DecidableEq V] {D : Digraph V} {W p r : ℕ}
    {P : Chain D W p} {F : Linkage D W}

/-- The fixed width-W linkage J of Appendix C. -/
public structure Rails (P : Chain D W p) (F : Linkage D W) : Prop where
  pos : 0 < p
  arcs : F.arcGraph ≤ P.graph
  first : F.starts ⊆ (P.cluster ⟨0,pos⟩).inputs
  last : F.ends ⊆ (P.cluster ⟨p-1,Nat.sub_lt pos (by decide)⟩).outputs

public theorem move (N : Normal P) {i : Fin p} {x y}
    (e : P.graph.Adj x y) (hx : x ∈ (P.cluster i).nodes) :
    y ∈ (P.cluster i).nodes ∨ ∃ j, j.val = i.val+1 ∧ y ∈ (P.cluster j).inputs := by
  rcases e with ⟨j,hj⟩|⟨j,h,hj⟩
  · obtain ⟨ha,hb,_⟩ := (P.cluster j).sub hj
    exact .inl (same P ha hx ▸ hb)
  obtain ⟨ha,hb⟩ := N.edge hj
  obtain rfl := same P ((P.cluster _).outgoing _ ha) hx
  exact .inr ⟨_,next (h.resolve_left (by decide)),hb⟩

namespace Rails

public theorem visit (F₀ : Rails P F) (N : Normal P) (a : Fin W) (i : Fin p) :
    ∃ v ∈ (F.paths a).verts, v ∈ (P.cluster i).inputs := by
  let Q := (castLink F F₀.arcs).paths a
  let hit j := ∃ v ∈ Q.verts, v ∈ (P.cluster j).inputs
  have all : ∀ x ∈ Q.verts, ∃ j, x ∈ (P.cluster j).nodes ∧ ∀ k ≤ j, hit k := by
    have ch : Q.verts.IsChain (fun x y ↦ P.graph.Adj x y ∧ y ∈ Q.verts) :=
      Q.chain.imp_of_mem_imp (fun _ _ _ hy e ↦ ⟨e,hy⟩)
    refine ch.induction _ _ ?_ ?_
    · rintro x y ⟨e,hy⟩ ⟨j,hj,all⟩
      rcases move N e hj with h|⟨k,hk,h⟩
      · exact ⟨j,h,all⟩
      refine ⟨k,(P.cluster k).incoming _ h,fun l hl ↦ ?_⟩
      rcases hl.eq_or_lt with rfl|ht
      · exact ⟨y,hy,h⟩
      exact all l (by omega)
    · have h := F₀.first (mem_image_of_mem _ (mem_univ a))
      refine fun _ ↦ ⟨_,(P.cluster _).incoming _ h,fun k hk ↦ ?_⟩
      have he : k = ⟨0,F₀.pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hk)
      exact ⟨Q.start,start_mem Q,he.symm ▸ h⟩
  obtain ⟨j,hj,hh⟩ := all _ (finish_mem Q)
  have h := F₀.last (mem_image_of_mem _ (mem_univ a))
  have he := same P hj ((P.cluster _).outgoing _ h)
  exact hh i (by rw [he]; exact Nat.le_sub_one_of_lt i.isLt)

public theorem order (F₀ : Rails P F) (N : Normal P) (a : Fin W) {i j : Fin p} {x y}
    (hx : x ∈ (F.paths a).verts) (hy : y ∈ (F.paths a).verts)
    (hi : x ∈ (P.cluster i).nodes) (hj : y ∈ (P.cluster j).nodes)
    (h : Visits.rank (F.paths a) x ≤ Visits.rank (F.paths a) y) : i ≤ j := by
  let Q := (castLink F F₀.arcs).paths a
  have reach : Relation.ReflTransGen P.graph.Adj x y :=
    Relation.ReflTransGen.mono (fun _ _ e ↦ e.1) _ _
      (subreach Q (fun _ ↦ True) hx hy h (fun _ _ _ _ ↦ trivial))
  suffices ∀ z, Relation.ReflTransGen P.graph.Adj x z → ∃ k, i ≤ k ∧ z ∈ (P.cluster k).nodes by
    obtain ⟨k,hk,hz⟩ := this _ reach
    rwa [← same P hz hj]
  intro z hz
  induction hz with
  | refl => exact ⟨i,le_rfl,hi⟩
  | tail _ e ih =>
    obtain ⟨k,hk,hz⟩ := ih
    rcases move N e hz with h|⟨m,hm,h⟩
    · exact ⟨k,hk,h⟩
    exact ⟨m,by omega,(P.cluster _).incoming _ h⟩

end Rails
end GroupOptimization.WallBridge.Lines
