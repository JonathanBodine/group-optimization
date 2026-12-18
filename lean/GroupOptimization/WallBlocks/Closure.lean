module

public import GroupOptimization.WallBlocks.Exterior
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# Closing through missed windows or constant-time windows

A direct separator proof handles both cases. A retained return may
exit the window only from its last outputs. A missed window is a
special case. The separator, the obstructed starts and the obstructed
finishes together can hit fewer than 3w retained paths.
-/

namespace GroupOptimization.WallBridge.Blocks.Window

open DirectedPaths FenceTraversals RootedWall Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {D : Digraph V}
    {W p l w r : ℕ} {P : Chain D W p} {R : Linkage D r} (J : Window p l)

public theorem close (N : Normal P) (hp : 0 < p) (h : Returns P hp R)
    (hint : J.Interior) (hw : w ≤ W) (wide : 3*w ≤ W)
    (I : Finset (Fin r)) (hi : 3*w ≤ I.card)
    (out : ∀ a ∈ I, ∀ x y, (R.paths a).toDirWalk.HasArc x y →
      x ∈ J.area P → y ∉ J.area P → x ∈ (P.cluster J.last).outputs) :
    Nonempty (VertexCycle (P.graph ⊔ R.arcGraph) w l) := by
  let H := P.graph ⊔ R.arcGraph
  let first := P.cluster ⟨0,hp⟩
  let last := P.cluster ⟨p-1,Nat.sub_lt hp (by decide)⟩
  suffices ∃ L : Linkage (J.exterior P H) w, L.starts ⊆ (P.cluster J.last).outputs ∧
      L.ends ⊆ (P.cluster J.first).inputs by
    obtain ⟨L,hs,ht⟩ := this
    exact J.cycle N hw le_sup_left L hs ht
  by_contra hn
  obtain ⟨A,B,sep,hx,hs,ht⟩ := obstacle _ _ hn
  obtain ⟨low,high⟩ := J.ends N le_sup_left hp hint sep (by omega) hs ht
  let X := A ∩ B ∪ (last.outputs ∩ B) ∪ (first.inputs ∩ A)
  have small : X.card < I.card := by
    have hc := (card_union_le (A ∩ B ∪ (last.outputs ∩ B)) (first.inputs ∩ A)).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left low _)) high)
    exact hc.trans_lt (by omega)
  obtain ⟨a,ha,free⟩ := survive (fun i ↦ {v | v ∈ (R.paths i).verts})
    (fun _ _ he ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ R.disjoint he h₁ h₂) small
  let Q := R.paths a
  have clear {x} (hx : x ∈ Q.verts) : x ∉ A ∩ B :=
    fun e ↦ free x hx (mem_union_left _ (mem_union_left _ e))
  have cover v : v ∈ A ∨ v ∈ B := mem_union.mp (sep.1.symm ▸ mem_univ _)
  have start : Q.start ∈ A := (cover _).resolve_right fun hb ↦
    free _ (start_mem _) (mem_union_left _ (mem_union_right _
      (mem_inter.mpr ⟨h.1 (mem_image_of_mem _ (mem_univ a)),hb⟩)))
  have prop : ∀ v ∈ Q.verts, v ∉ J.area P → v ∈ A := by
    have ch : Q.verts.IsChain (fun x y ↦ Q.toDirWalk.HasArc x y) :=
      List.isChain_iff_getElem.mpr (fun i hi ↦ at_arc _ i hi)
    have ch' := ch.imp_of_mem_imp (S := fun x y ↦ x ∈ Q.verts ∧ Q.toDirWalk.HasArc x y)
      (fun _ _ hm _ e ↦ ⟨hm,e⟩)
    refine ch'.induction (fun v ↦ v ∉ J.area P → v ∈ A) _ ?_ (fun _ _ ↦ start)
    intro x y e ih ny
    have step := fun hx ↦ out a ha x y e.2 hx ny
    have head : x ∈ A := by
      by_cases hx : x ∈ J.area P
      · exact hs (step hx)
      exact ih hx
    by_contra nb
    apply sep.2 x (mem_sdiff.mpr ⟨head,fun h' ↦ clear e.1 (mem_inter.mpr ⟨head,h'⟩)⟩) y
      (mem_sdiff.mpr ⟨(cover y).resolve_left nb,nb⟩)
    exact ⟨.inr ⟨a,e.2⟩,step,fun hm ↦ (ny hm).elim⟩
  have end_mem : Q.finish ∈ first.inputs := h.2 (mem_image_of_mem _ (mem_univ a))
  have away : Q.finish ∉ J.area P := by
    intro hm
    have h₀ : J.start ≤ 0 := ((J.mem (first.incoming _ end_mem)).mp hm).1
    exact hint.1.not_ge h₀
  exact free _ (finish_mem Q) (mem_union_right _
    (mem_inter.mpr ⟨end_mem,prop _ (finish_mem Q) away⟩))

public theorem missed (N : Normal P) (hp : 0 < p) (h : Returns P hp R)
    (hint : J.Interior) (wide : 3*w ≤ W) (hn : ¬Nonempty (VertexCycle (P.graph ⊔ R.arcGraph) w l))
    (I : Finset (Fin r))
    (miss : ∀ a ∈ I, ∀ v ∈ (R.paths a).verts, v ∉ J.area P) : I.card < 3*w := by
  by_contra! large
  apply hn (J.close N hp h hint (by omega) wide I large ?_)
  intro a ha x y e hx _
  exact (miss a ha x (List.of_mem_zip e).1 hx).elim

end GroupOptimization.WallBridge.Blocks.Window
