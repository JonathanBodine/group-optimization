import GeneralDeltaChallenges.Mesh
import GeneralDeltaIP.MeshBridge.Results
import GeneralDeltaIP.RobustMarks.Remove

/-! # Every state in a nontrivial fence lies on the given sheet -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Mesh

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}

open FenceClosure

private theorem line {a : Set (State V)} (edges : ∀ ⦃x y⦄, D.Adj x y → x ∈ a ∧ y ∈ a)
    (L : DirPath D) {u v : State V} (hu : u ∈ L.verts) (hv : v ∈ L.verts) (ne : u ≠ v) :
    ∀ x ∈ L.verts, x ∈ a := by
  obtain ⟨⟨L,nonempty,chain⟩,_⟩ := L
  change u ∈ L at hu
  change v ∈ L at hv
  match L with
  | [] => exact (nonempty rfl).elim
  | [_] => exact (ne ((List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm)).elim
  | p :: q :: W =>
    apply chain.induction (fun x ↦ x ∈ a) _ (fun _ _ e _ ↦ (edges e).2)
    exact fun _ ↦ (edges (List.isChain_cons_cons.mp chain).1).1

private theorem crossed {a : Set (State V)} (edges : ∀ ⦃x y⦄, D.Adj x y → x ∈ a ∧ y ∈ a)
    (L : DirPath D) (P : Linkage D n) (size : 2 ≤ n)
    (meet : ∀ i, ∃ x ∈ L.verts, x ∈ (P.paths i).verts) : ∀ x ∈ L.verts, x ∈ a := by
  obtain ⟨x,hx,tx⟩ := meet ⟨0,by omega⟩
  obtain ⟨y,hy,ty⟩ := meet ⟨1,by omega⟩
  exact line edges L hx hy (fun e ↦ P.disjoint (by simp) tx (e.symm ▸ ty))

theorem on_sheet {a : Set (State V)} (edges : ∀ ⦃x y⦄, D.Adj x y → x ∈ a ∧ y ∈ a)
    (hs : 2 ≤ s) (F : AlternatingFence D (2*s) s) (v : State V)
    (hv : F.UsesVertex v) : v ∈ a := by
  have meet (i j) : ∃ x ∈ (F.rows.paths i).verts, x ∈ (F.cols.paths j).verts := by
    have hit : (F.contact i j).start ∈ (F.contact i j).verts := List.head_mem _
    exact ⟨_,(F.onRow i j).sublist.subset hit,(F.onCol i j).sublist.subset hit⟩
  rcases hv with ⟨i,hi⟩|⟨j,hj⟩
  · exact crossed edges _ _ hs (meet i) _ hi
  apply crossed edges _ F.rows (by omega) _ _ hj
  intro i
  obtain ⟨x,l,r⟩ := meet i j
  exact ⟨x,r,l⟩

end GroupOptimization.GeneralDeltaIP.Flow.Mesh
