import GroupOptimization.WallSweep.Main
import GroupOptimization.GroupConstrainedIP.Lemmas.Projection

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Residual

open DirectedPaths GainGraphs FenceTraversals
open scoped Classical

variable {V E : Type} {D : GainMultidigraph V E Unit} {u v : ℕ}

/-- A consecutive interval of vertices uses the corresponding interval of
arcs of the original walk, even in the presence of parallel arcs. -/
private theorem clip {u v : V} {es : List E} (h : Follows D u es v)
    (xs : List V) (hn : xs ≠ []) (nd : xs.Nodup)
    (sub : xs <:+: u :: es.map D.head) :
    ∃ P : ArcPath D, P.toWalk.verts = xs ∧ P.arcs <:+: es := by
  obtain ⟨l,r,hr⟩ := sub
  induction l generalizing es u with
  | nil =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨rfl,he⟩ := List.cons.inj hr
      have ha : Follows D x (es.take xs.length ++ es.drop xs.length) v := by simpa using h
      obtain ⟨y,hy,_⟩ := (follows_append _ _).mp ha
      change xs ++ r = es.map D.head at he
      have eq : (es.take xs.length).map D.head = xs := by
        rw [List.map_take, ← he, List.take_left]
      refine ⟨⟨⟨x,y,es.take xs.length,hy⟩,?_⟩,?_,⟨[],es.drop xs.length,by simp⟩⟩
      · simpa only [Walk.verts,eq] using nd
      · simp [Walk.verts,eq]
  | cons x l ih =>
    cases es with
    | nil =>
      have hi := congrArg List.length hr
      simp only [List.length_append,List.length_cons,List.map_nil,List.length_nil] at hi
      have := List.length_pos_iff.mpr hn
      omega
    | cons e es =>
      obtain ⟨P,hp,l',r',eq⟩ := ih h.2 (List.cons.inj hr).2
      exact ⟨P,hp,e :: l',r',by simp [eq.symm]⟩

theorem sections (L : ArcLinkage D u) (T : Linkage D.digraph v)
    (f : Fin v → Fin u) (sub : ∀ i, (T.paths i).IsSubpath ((project L).paths (f i))) :
    ∃ U : ArcLinkage D v, project U = T ∧ ∀ i,
      (U.path i).toWalk.verts <:+: (L.path (f i)).toWalk.verts ∧
      (U.path i).arcs <:+: (L.path (f i)).arcs := by
  choose p hp hs using fun i ↦ clip (L.path (f i)).follows (T.paths i).verts
    (T.paths i).nonempty (T.paths i).nodup (sub i)
  let U : ArcLinkage D v := ⟨p,fun i j hij ↦ by simpa [hp] using T.disjoint hij⟩
  have eq : project U = T := by
    have eqp : (project U).paths = T.paths := by
      funext i
      have he : ((project U).paths i).verts = (T.paths i).verts := hp i
      generalize (project U).paths i = a at *
      generalize T.paths i = b at *
      rcases a with ⟨⟨a,_,_⟩,_⟩
      rcases b with ⟨⟨b,_,_⟩,_⟩
      change a = b at he
      cases he
      rfl
    generalize project U = W at eqp ⊢
    cases W; cases T; cases eqp; rfl
  refine ⟨U,eq,fun i ↦ ⟨?_,hs i⟩⟩
  rw [show (U.path i).toWalk.verts = _ from hp i]
  exact sub i

theorem wholePaths (L : ArcLinkage D u) (T : Linkage D.digraph v)
    (f : Fin v ↪ Fin u) (sub : ∀ i, T.paths i = (project L).paths (f i)) :
    ∃ U : ArcLinkage D v, project U = T ∧ ∀ i, U.path i = L.path (f i) := by
  let U : ArcLinkage D v := ⟨fun i ↦ L.path (f i),fun _ _ h ↦ L.disjoint (f.injective.ne h)⟩
  refine ⟨U,?_,fun _ ↦ rfl⟩
  have eqp : (project U).paths = T.paths := funext fun i ↦ (sub i).symm
  generalize project U = W at eqp ⊢
  cases W; cases T; cases eqp; rfl

end GroupOptimization.GroupConstrainedIP.Residual
