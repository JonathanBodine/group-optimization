module

public import GroupOptimization.WallBlocks.Closure
import all GroupOptimization.Digraph.OrderedTraversalFence
import all GroupOptimization.EP.MinimalLinkageWall

/-!
# Residual times on a path of well-linked sets

Only the assertions of Claim C.B are used. The tails of the strict
jumps at a fixed level form an exceptional set of size at most r.
Any interior window at that level avoiding these tails can close.
-/

namespace GroupOptimization.WallBridge.Blocks

open DirectedPaths FenceTraversals LinkageWall RootedWall Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {D : Digraph V} {W p r w l : ℕ}

public structure Timing (P : Chain D W p) (R : Linkage D r) where
  d : V → ℤ
  X : ℤ → Finset V
  step : ∀ x y, R.arcGraph.Adj x y → d x ≤ d y ∧ (¬ P.graph.Adj x y → d x < d y)
  cut : ∀ b, (X b).card ≤ r ∧ SublevelIsSuffix P.graph d b (X b)

variable {P : Chain D W p} {R : Linkage D r}

namespace Timing

variable (T : Timing P R)

public theorem mono (a : Fin r) {x y} (hx : x ∈ (R.paths a).verts) (hy : y ∈ (R.paths a).verts)
    (h : Visits.rank (R.paths a) x ≤ Visits.rank (R.paths a) y) :
    T.d x ≤ T.d y := by
  let Q := R.paths a
  have step (u v : ℕ) (hu : u < Q.verts.length) (hv : v < Q.verts.length) (le : u ≤ v) :
      T.d Q.verts[u] ≤ T.d Q.verts[v] := by
    induction v with
    | zero => obtain rfl := Nat.le_zero.mp le; rfl
    | succ v ih =>
      rcases le.eq_or_lt with rfl|lt
      · exact le_rfl
      exact (ih (by omega) (by omega)).trans (T.step _ _ ⟨a,at_arc _ v hv⟩).1
  have ht := step _ _ (List.idxOf_lt_length_of_mem hx) (List.idxOf_lt_length_of_mem hy) h
  change T.d (Q.verts.get _) ≤ T.d (Q.verts.get _) at ht
  rwa [lookup (P := Q) hx,lookup (P := Q) hy] at ht

public theorem edge {b : ℤ} {x y} (e : P.graph.Adj x y) (hx : x ∉ T.X b) (hy : y ∉ T.X b)
    (h : T.d x ≤ b) : T.d y ≤ b := by
  by_cases he : x = y
  · rwa [← he]
  let Q : DirPath P.graph := ⟨⟨[x,y],by simp,by simp [e]⟩,by simp [he]⟩
  exact (T.cut b).2 Q (by simp [DirWalk.Avoids,Q,hx,hy])
    ⟨0,by simp [Q]⟩ ⟨1,by simp [Q]⟩ (show (0:ℕ) ≤ 1 by decide) h

public theorem jumps [Fintype V] (b : ℤ) :
    ∃ Y : Finset V, Y.card ≤ r ∧ ∀ x y, R.arcGraph.Adj x y →
      T.d x = b → x ∉ Y → P.graph.Adj x y := by
  let S (a : Fin r) := univ.filter fun x ↦ T.d x = b ∧
    ∃ y, (R.paths a).toDirWalk.HasArc x y ∧ b < T.d y
  have small a : (S a).card ≤ 1 := by
    have last {x v} (h : x ∈ S a) (hv : v ∈ (R.paths a).verts) (ht : T.d v = b) :
        pos (R.paths a) v ≤ pos (R.paths a) x := by
      obtain ⟨_,_,y,e,hy⟩ := mem_filter.mp h
      obtain ⟨_,hm,he⟩ := arc_pos e
      by_contra! hl
      exact hy.not_ge ((T.mono a hm hv (show pos _ _ ≤ pos _ _ by rw [he]; exact hl)).trans_eq ht)
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨_,ha,z,hz,_⟩ := mem_filter.mp hx
    obtain ⟨_,hb,t,hv,_⟩ := mem_filter.mp hy
    have h₁ := (arc_pos hz).1
    have h₂ := (arc_pos hv).1
    exact pos_inj h₁ h₂ (le_antisymm (last hy h₁ ha) (last hx h₂ hb))
  refine ⟨univ.biUnion S,?_,?_⟩
  · simpa using card_biUnion_le_card_mul univ S 1 (fun i _ ↦ small i)
  rintro x y ⟨a,e⟩ hx hn
  by_contra ne
  exact hn (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,hx,y,e,
    hx ▸ (T.step _ _ ⟨a,e⟩).2 ne⟩⟩)

public theorem flat [Fintype V] (N : Normal P) (hp : 0 < p) (h : Returns P hp R)
    (hw : 3*w ≤ r) (hW : r ≤ W) (b : ℤ) :
    ∃ Y : Finset V, Y.card ≤ r ∧ ∀ J : Window p l, J.Interior →
      (∀ x ∈ J.area P, T.d x = b ∧ x ∉ Y) →
      Nonempty (VertexCycle (P.graph ⊔ R.arcGraph) w l) := by
  obtain ⟨Y,hy,he⟩ := T.jumps b
  refine ⟨Y,hy,fun J hj hm ↦ J.close N hp h hj (by omega) (hw.trans hW)
    univ (by simpa using hw) ?_⟩
  intro i _ x y e hx hn
  exact J.leaving N (he _ _ ⟨i,e⟩ (hm _ hx).1 (hm _ hx).2) hx hn

end Timing
end GroupOptimization.WallBridge.Blocks
