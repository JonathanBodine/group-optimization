import GroupOptimization.GroupConstrainedIP.Lemmas.LinkageData
import GroupOptimization.Digraph.ResidualOrdering

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open GainGraphs
open scoped Classical

namespace Residual

open DirectedPaths

variable {V E : Type} {D : GainMultidigraph V E Unit} {r : ℕ}

/-- Project to adjacency, retaining precisely the successive pairs of the original path. -/
def projectPath (P : ArcPath D) : DirPath D.digraph := by
  have chain {x y : V} {l : List E} (h : Follows D x l y) :
      (x :: l.map D.head).IsChain D.digraph.Adj := by
    induction l generalizing x with
    | nil => exact .singleton _
    | cons a l ih => exact List.isChain_cons_cons.mpr ⟨⟨a,h.1,rfl⟩,ih h.2⟩
  exact ⟨⟨P.toWalk.verts, List.cons_ne_nil _ _, chain P.follows⟩,P.simple⟩

def project (R : ArcLinkage D r) : Linkage D.digraph r :=
  ⟨fun i ↦ projectPath (R.path i), R.disjoint⟩

theorem ends (R : ArcLinkage D r) : (project R).ends = R.ends := by
  unfold Linkage.ends ArcLinkage.ends
  congr 1
  funext i
  change (R.path i).toWalk.verts.getLast _ = _
  simp [walk_verts_eq]

theorem adjacency (R : ArcLinkage D r) (x y : V) :
    (project R).arcGraph.Adj x y ↔ ∃ a ∈ (track R).edges, D.tail a = x ∧ D.head a = y := by
  have pairs {u v : V} {l : List E} (h : Follows D u l v) :
      (u :: l.map D.head).zip (l.map D.head) = l.map fun a ↦ (D.tail a,D.head a) := by
    induction l generalizing u with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.zip_cons_cons,ih h.2,List.map_cons,h.1]
  have edge (i : Fin r) : ((project R).paths i).toDirWalk.HasArc x y ↔
      ∃ a ∈ (R.path i).arcs, D.tail a = x ∧ D.head a = y := by
    change (x,y) ∈ ((R.path i).start :: (R.path i).arcs.map D.head).zip
      ((R.path i).arcs.map D.head) ↔ _
    rw [pairs (R.path i).follows]
    simp only [List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨a,ha,hx,hy⟩ := (edge i).mp hi
    exact ⟨a,⟨i,ha⟩,hx,hy⟩
  · rintro ⟨a,⟨i,ha⟩,hx,hy⟩
    exact ⟨i,(edge i).mpr ⟨a,ha,hx,hy⟩⟩

def graph (D : GainMultidigraph V E Unit) (F : Region V E) : _root_.Digraph V :=
  ⟨fun x y ↦ ∃ a ∈ F.edges, D.tail a = x ∧ D.head a = y⟩

theorem liftPath {H : _root_.Digraph V} {S : Set E}
    (he : ∀ x y, H.Adj x y → ∃ a ∈ S, D.tail a = x ∧ D.head a = y) (P : DirPath H) :
    ∃ Q : ArcPath D, Q.start = P.start ∧ Q.finish = P.finish ∧
      Q.toWalk.verts = P.verts ∧ ∀ a ∈ Q.arcs, a ∈ S := by
  have lift {x : V} {l : List V} (h : (x :: l).IsChain H.Adj) :
      ∃ xs, Follows D x xs ((x :: l).getLast (by simp)) ∧ xs.map D.head = l ∧
        ∀ a ∈ xs, a ∈ S := by
    induction l generalizing x with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons y l ih =>
      obtain ⟨hxy,h⟩ := List.isChain_cons_cons.mp h
      obtain ⟨a,ha,hx,hy⟩ := he x y hxy
      obtain ⟨xs,hf,hm,hs⟩ := ih h
      exact ⟨a :: xs,⟨hx,hy ▸ hf⟩,by simp [hy,hm],by simpa using And.intro ha hs⟩
  obtain ⟨⟨vs,hv,hc⟩,hn⟩ := P
  cases vs with
  | nil => contradiction
  | cons x l =>
    obtain ⟨xs,hf,hm,hs⟩ := lift hc
    let W : Walk D := ⟨x,_,xs,hf⟩
    have hw : W.verts = x :: l := by simp [W,Walk.verts,hm]
    exact ⟨⟨W,hw ▸ hn⟩,rfl,rfl,hw,hs⟩

end Residual

end GroupOptimization.GroupConstrainedIP
