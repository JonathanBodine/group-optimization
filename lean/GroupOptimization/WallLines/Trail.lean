module

public import GroupOptimization.WallLines.Rails
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# A path visiting arbitrary specified inputs in consecutive clusters

Stay in each cluster while changing to the output matched to the next
chosen input. The cluster sets are disjoint, so the resulting directed
path has no repeats.
-/

namespace GroupOptimization.WallBridge.Lines

open DirectedPaths FenceTraversals Blocks Finset

variable {V : Type*} [DecidableEq V] {D : Digraph V} {W p u : ℕ}
    {P : Chain D W p}

omit [DecidableEq V] in
private theorem stitch (Q S : DirPath D) (e : D.Adj Q.finish S.start)
    (h : Q.verts.Disjoint S.verts) :
    ∃ T : DirPath D, T.start = Q.start ∧ T.verts = Q.verts ++ S.verts := by
  have hne : Q.verts ++ S.verts ≠ [] := by simp [Q.nonempty]
  have chain : (Q.verts ++ S.verts).IsChain D.Adj := by
    refine List.isChain_append.mpr ⟨Q.chain,S.chain,?_⟩
    rw [List.getLast?_eq_some_getLast Q.nonempty,List.head?_eq_some_head S.nonempty]
    simpa [DirWalk.finish,DirWalk.start] using e
  exact ⟨⟨⟨_,hne,chain⟩,List.nodup_append'.mpr ⟨Q.nodup,S.nodup,h⟩⟩,
    List.head_append_of_ne_nil Q.nonempty,rfl⟩

private theorem local_path (i : Fin p) {x y : V}
    (hx : x ∈ (P.cluster i).inputs) (hy : y ∈ (P.cluster i).outputs) :
    ∃ Q : DirPath P.graph, Q.start = x ∧ Q.finish = y ∧
      ∀ v ∈ Q.verts, v ∈ (P.cluster i).nodes := by
  obtain ⟨L,hl,hr⟩ := (P.cluster i).linked {x} {y} (singleton_subset_iff.mpr hx)
    (singleton_subset_iff.mpr hy) (by simp)
  let a : Fin ({x} : Finset V).card := ⟨0,by simp⟩
  let Q := L.paths a
  have hs : Q.start = x := mem_singleton.mp (hl ▸
    (show Q.start ∈ L.starts from mem_image_of_mem _ (mem_univ a)))
  have ht : Q.finish = y := mem_singleton.mp (hr ▸
    (show Q.finish ∈ L.ends from mem_image_of_mem _ (mem_univ a)))
  refine ⟨castPath Q (fun e ↦ .inl ⟨i,arc_adj e⟩),hs,ht,?_⟩
  exact Q.chain.induction (· ∈ (P.cluster i).nodes) _
    (fun _ _ e _ ↦ ((P.cluster i).sub e).2.1)
    (fun _ ↦ (P.cluster i).incoming Q.start (hs.symm ▸ hx))

public theorem trail (N : Normal P) (B : Window p u) (x : Fin u → V)
    (hx : ∀ i, x i ∈ (P.cluster (B.idx i)).inputs) :
    ∃ Q : DirPath P.graph, Q.start = x ⟨0,B.pos⟩ ∧
      (∀ i, x i ∈ Q.verts) ∧ ∀ v ∈ Q.verts, v ∈ B.area P := by
  induction u with
  | zero => exact (Nat.lt_irrefl _ B.pos).elim
  | succ u ih =>
    by_cases hu : u = 0
    · subst u
      let Q : DirPath P.graph := ⟨⟨[x 0],by simp,by simp⟩,by simp⟩
      refine ⟨Q,rfl,fun i ↦ ?_,fun v hv ↦ ?_⟩
      · rw [show i = 0 by omega]
        exact start_mem Q
      change v ∈ [x 0] at hv
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨0,(P.cluster _).incoming _ (hx 0)⟩
    let J : Window p u := ⟨B.start+1,Nat.pos_of_ne_zero hu,by have := B.ok; omega⟩
    have idx j : J.idx j = B.idx j.succ := Fin.ext (by simp only [Window.idx,J,Fin.val_succ]; omega)
    obtain ⟨S,hs,vis,stay⟩ := ih J (fun i ↦ x i.succ) (by intro i; rw [idx]; exact hx _)
    have g : (B.idx 0).val+1 < p := B.succ 0 (by simp [Nat.pos_of_ne_zero hu])
    have he : after (B.idx 0) = J.first := Fin.ext (by rw [Blocks.next g,J.first_val]; rfl)
    have ht : S.start ∈ (P.link (B.idx 0) (.inr g)).ends := by
      rw [P.to_in,he,hs,Window.first,idx]
      exact hx _
    obtain ⟨a,_,ha⟩ := mem_image.mp ht
    obtain ⟨Q,hq,hf,inside⟩ := local_path (B.idx 0) (hx 0) (output (P := P) _ (.inr g) a)
    have edge : P.graph.Adj Q.finish S.start := by
      rw [hf,← ha]
      exact N.cross _ _ _
    have diff : Q.verts.Disjoint S.verts := by
      intro v hv hw
      have hm := (J.mem (inside _ hv)).mp (stay _ hw)
      have : B.start+1 ≤ B.start+0 := hm.1
      omega
    obtain ⟨T,h₁,h₂⟩ := stitch Q S edge diff
    refine ⟨T,h₁.trans hq,?_,?_⟩
    · intro i
      induction i using Fin.cases
      · rw [← show Q.start = x 0 from hq,h₂]
        exact List.mem_append_left _ (start_mem _)
      rename_i j
      rw [h₂]
      exact List.mem_append_right _ (vis j)
    intro v hv
    rw [h₂] at hv
    rcases List.mem_append.mp hv with h|h
    · exact ⟨0,inside _ h⟩
    obtain ⟨j,hj⟩ := stay _ h
    exact ⟨_,idx j ▸ hj⟩

end GroupOptimization.WallBridge.Lines
