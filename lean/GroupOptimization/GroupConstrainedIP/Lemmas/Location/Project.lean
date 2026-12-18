import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Fibers

/-!
# The graph of parts with a single arc for every adjacency
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Location

open GainGraphs DirectedPaths Residual Finset RootedWall BrambleWall
open scoped Classical

variable {V E : Type} {D : GainMultidigraph V E Unit} {P : Finset (Finset V)}
  {s : ℕ} {Q : Finset V → Finset V}

abbrev Arcs (H : _root_.Digraph V) := {a : V × V // H.Adj a.1 a.2}

def named (H : _root_.Digraph V) : GainMultidigraph V (Arcs H) Unit :=
  ⟨⟨fun a ↦ a.1.1,fun a ↦ a.1.2⟩,fun _ ↦ ()⟩

theorem recoverGraph (H : _root_.Digraph V) : (named H).digraph = H := by
  have equal : (named H).digraph.Adj = H.Adj := by
    funext x y
    apply propext
    constructor
    · rintro ⟨⟨⟨a,b⟩,h⟩,rfl,rfl⟩
      exact h
    · exact fun h ↦ ⟨⟨(x,y),h⟩,rfl,rfl⟩
  exact congrArg _root_.Digraph.mk equal

theorem bramble_to {B : Finset (Finset V)} (hB : IsIntersectingBramble D B) :
    SimpleIsIntersectingBramble D.digraph B := by
  refine ⟨?_,hB.2⟩
  intro S hS
  refine ⟨(hB.1 S hS).1,?_⟩
  intro x hx y hy
  obtain ⟨p,hs,hf,hv⟩ := (hB.1 S hS).2 _ hx _ hy
  refine ⟨projectPath p,hs,?_,hv⟩
  change p.toWalk.verts.getLast _ = y
  simp [walk_verts_eq,hf]

theorem bramble_from {B : Finset (Finset V)} (hB : SimpleIsIntersectingBramble D.digraph B) :
    IsIntersectingBramble D B := by
  refine ⟨?_,hB.2⟩
  intro S hS
  refine ⟨(hB.1 S hS).1,?_⟩
  intro x hx y hy
  obtain ⟨p,hs,hf,hv⟩ := (hB.1 S hS).2 _ hx _ hy
  obtain ⟨q,he,ht,eq⟩ := walkOfPath p
  exact ⟨q,he.trans hs,ht.trans hf,by rw [eq]; exact hv⟩

theorem returnWalk {x y : V} {X : Finset V} (h : WalkAvoiding D.digraph x y X) :
    ∃ W : Walk D, W.start = x ∧ W.finish = y ∧ W.Avoids X := by
  obtain ⟨p,hs,ht,hv⟩ := walkAvoiding_simple h
  obtain ⟨q,he,hf,eq⟩ := walkOfPath p
  exact ⟨_,he.trans hs,hf.trans ht,fun _ h ↦ hv _ (eq ▸ h)⟩

theorem presentation [Fintype V] (hp : FinalQuotient D.digraph Q s P) :
    ∃ π : V → P, Bundle D (named (quotientDigraph D.digraph P).val) π ∧ ∀ x, x ∈ (π x).val := by
  let π := fun x ↦ (hp.2.1 x).choose
  have hm (x) : x ∈ (π x).val := (hp.2.1 x).choose_spec.1
  have key (x : V) (a : P) (h : x ∈ a.val) : π x = a :=
    ((hp.2.1 x).choose_spec.2 a h).symm
  have strong (a : P) := (hp.2.2.1 a).1
  refine ⟨π,⟨?_,?_,?_⟩,hm⟩
  · intro a
    obtain ⟨x,hx⟩ := (strong a).1
    exact ⟨x,key _ _ hx⟩
  · intro x y eq
    have hy : y ∈ (π x).val := by rw [eq]; exact hm y
    obtain ⟨p,hs,ht,hv⟩ := (strong _).2 x (hm x) y hy
    exact ⟨p,hs,ht,fun z hz ↦ key z _ (hv _ hz)⟩
  · intro a b he
    rw [recoverGraph] at he
    obtain ⟨_,x,hx,y,hy,hadj⟩ := he
    exact ⟨x,y,key x _ hx,key y _ hy,hadj⟩

end GroupOptimization.GroupConstrainedIP.Location
