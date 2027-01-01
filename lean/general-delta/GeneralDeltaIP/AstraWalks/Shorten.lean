import GeneralDeltaChallenges.AstraWalksShifts
import GroupOptimization.Digraph.OrderedTraversalFence

/-! # Taking inclusive contact hulls along subfamilies of a fence -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}



open FenceTraversals
open private extremePositions slice_exact lookup infix_between prior_of_sub fiber
  from GroupOptimization.Digraph.OrderedTraversalFence

theorem monochrome {β : Type} [Fintype β] [Nonempty β] (c : Fin n → β)
    (hn : w * Fintype.card β ≤ n) : ∃ e : Fin w ↪o Fin n, ∃ b, ∀ i, c (e i) = b :=
  fiber c (by rwa [mul_comm])

theorem shorten (P : DirPath D) (C : Fin n → DirPath D) (hn : 0 < n)
    (sub : ∀ i, (C i).IsSubpath P) :
    ∃ Q : DirPath D, Q.IsSubpath P ∧ (∀ i, (C i).IsSubpath Q) ∧
      (∃ i, Q.start ∈ (C i).verts) ∧ (∃ i, Q.finish ∈ (C i).verts) := by
  let Z : Set (State V) := {x | ∃ i, x ∈ (C i).verts}
  let i : Fin n := ⟨0,hn⟩
  have a : (C i).start ∈ (C i).verts := List.head_mem _
  obtain ⟨s,t,l,r,ext⟩ := extremePositions P Z
    ⟨_,(sub i).sublist.subset a,i,a⟩
  obtain ⟨Q,q,u,v,hit⟩ := slice_exact P s t (ext s l).2
  have incl (j) (x) (m : x ∈ (C j).verts) : x ∈ Q.verts := by
    have h := (sub j).sublist.subset m
    exact (hit x).mpr ⟨h,ext ⟨_,List.idxOf_lt_length_of_mem h⟩
      (by rw [lookup h]; exact ⟨j,m⟩)⟩
  exact ⟨Q,q,fun j ↦ infix_between (sub j) q (incl j _ (List.head_mem _))
    (incl j _ (List.getLast_mem _)),u.symm ▸ l,v.symm ▸ r⟩

theorem Fence.trim (F : Fence D r n) (e : Fin w ↪o Fin n) (hr : 0 < r) (hw : 0 < w) :
    ∃ Y, F.Trim e Y := by
  choose R rs ri ra rb using fun i ↦ shorten (F.rows.paths i)
    (fun j ↦ F.contact i (e j)) hw (fun j ↦ F.onRow i (e j))
  choose C cs ci ca cb using fun j ↦ shorten (F.cols.paths (e j))
    (fun i ↦ F.contact i (e j)) hr (fun i ↦ F.onCol i (e j))
  let L : Linkage D r := ⟨R, fun i j ne _ a b ↦
    F.rows.disjoint ne ((rs i).sublist.subset a) ((rs j).sublist.subset b)⟩
  let H : Linkage D w := ⟨C, fun i j ne _ a b ↦
    F.cols.disjoint (e.injective.ne ne) ((cs i).sublist.subset a) ((cs j).sublist.subset b)⟩
  have order (i j k) (h : j < k) :
      if i.val % 2 = 0 then PrecedesOn (R i) (F.contact i (e j)) (F.contact i (e k))
      else PrecedesOn (R i) (F.contact i (e k)) (F.contact i (e j)) := by
    have d := F.rowOrder i _ _ (e.strictMono h)
    split <;> rename_i p <;> simp [p] at d <;> exact prior_of_sub (rs i) d
  let Y : Fence D r w := ⟨L,H,fun i j ↦ F.contact i (e j),ri,fun i j ↦ ci j i,
    fun i j x a b ↦ F.allCommon i _ x ((rs i).sublist.subset a) ((cs j).sublist.subset b),
    fun j i k h ↦ prior_of_sub (cs j) (F.colOrder _ i k h),order⟩
  have row (i x) (a : ∃ j, x ∈ (F.contact i (e j)).verts) : H.UsesVertex x := by
    obtain ⟨j,m⟩ := a
    exact ⟨j,(ci j i).sublist.subset m⟩
  have col (j x) (a : ∃ i, x ∈ (F.contact i (e j)).verts) : L.UsesVertex x := by
    obtain ⟨i,m⟩ := a
    exact ⟨i,(ri i j).sublist.subset m⟩
  exact ⟨Y,⟨fun i ↦ ⟨row i _ (ra i),row i _ (rb i)⟩,fun j ↦ ⟨col j _ (ca j),col j _ (cb j)⟩⟩,
    rs,cs,fun _ _ ↦ rfl⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns

