import GeneralDeltaChallenges.SceneWidth
import GeneralDeltaIP.Scenery.Results
import GeneralDeltaIP.BoxBranchSets.Results
import GeneralDeltaIP.GridBasis.Edges
import GeneralDeltaIP.Grid.Bounds

/-! # A physical grid model survives in the projected scene -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Binary Replication Grid Interior Relations
open scoped Classical

private theorem physicalMinor {E V : Type} (G : Scene E V) (S : Set E) :
    HasMinor (project (total G) S)
      (LinearMap.range (Clique.cuts (G.a ∘ (Subtype.val : ↥(G.graph ∩ S) → E))
        (G.b ∘ Subtype.val))) := by
  let i : ↥(G.graph ∩ S) → S := fun e ↦ ⟨e.val,e.property.2⟩
  have inj : Function.Injective i :=
    fun _ _ eq ↦ Subtype.ext (congrArg (Subtype.val : S → E) eq)
  have eq : copies (project (total G) S) i =
      LinearMap.range (Clique.cuts (G.a ∘ (Subtype.val : ↥(G.graph ∩ S) → E))
        (G.b ∘ Subtype.val)) := by
    ext w
    rw [mem_copies]
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      obtain ⟨x,z,_,rfl⟩ := (totalSpec G v).mp hv
      refine ⟨x,?_⟩
      funext e
      exact (ite_eq_left e.property.1 : wave G G.graph x z e.val = _).symm
    rintro ⟨x,rfl⟩
    have hw := (totalSpec G (wave G G.graph x 0)).mpr ⟨x,0,G.hidden.zero_mem,rfl⟩
    refine ⟨_,⟨_,hw,rfl⟩,?_⟩
    funext e
    exact ite_eq_left e.property.1
  rw [← eq]
  exact Minor.refl.has.read_inj inj

theorem gridMinor : GridMinor := by
  intro E V _ _ n G S R model
  have distinct : BoxGrid.Distinct (left : Edge n → Vertex n) right := by
    refine ⟨GridBasis.different,?_⟩
    intro e f eq
    apply GridBasis.distinguish
    intro p
    have val (i : Edge n) : difference n p i = p (left i) + p (right i) :=
      GridBasis.value p i
    rw [val,val]
    rcases eq with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
    rw [l,r,add_comm]
  have diff : difference n = Clique.cuts left right := by
    exact LinearMap.ext fun p ↦ funext (GridBasis.value p)
  rw [Grid.gradient,diff]
  refine (physicalMinor G S).trans
    (BoxGrid.branchMinor _ _ _ _ R distinct model.apart model.live ?_ ?_)
  · intro j w flat
    apply model.tied j w
    rintro _ hx _ hy ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact flat ⟨e,he⟩ hx hy
    exact (flat ⟨e,he⟩ hy hx).symm
  intro e
  obtain ⟨_,hx,_,hy,l,hl,adj⟩ := model.crosses e
  refine ⟨⟨l,hl⟩,?_⟩
  rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨hx,hy⟩
  exact .inr ⟨hy,hx⟩

theorem gridWide : GridWide := by
  intro E V _ _ n G S R model
  exact (Grid.lowerBounds _ n (gridMinor G S R model)).2

end GroupOptimization.GeneralDeltaIP.Scenery
