import GeneralDeltaIP.Paper3.DiamondEmbed
import GeneralDeltaIP.BoxBranchSets.Results
import GeneralDeltaIP.GridBasis.Edges
import GeneralDeltaIP.PruneGrid.Results

/-!
# Linear-order balancing for arbitrary binary grid gains
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Diamond

open Binary Relations Function
open Module (finrank)
open scoped Classical

variable {n m r k : ℕ} {I : Type}
variable {w : Bits (Tile n)} {u : Bits (Place n)} {A B X K : Set (Place n)} {e : Tile n}
variable {w' : Bits (Tile n)} {u' : Bits (Place n)} {h v : ℕ → ℕ}

open WallGraph Grid Interior
variable {E P : Type} {a b : E → P} {S : Set E} {i j k l : Fin (m+1)}

theorem grid_eq_graph (m : ℕ) :
    Grid.gradient m = graph (left : Edge m → Vertex m) right := by
  have diff : difference m = Clique.cuts left right := LinearMap.ext fun p ↦ funext (GridBasis.value p)
  rw [Grid.gradient,diff]
  rfl

theorem graph_project (a b : E → P) (S : Set E) :
    project (graph a b) S =
      LinearMap.range (Clique.cuts (a ∘ (Subtype.val : S → E)) (b ∘ Subtype.val)) := by
  ext x
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,rfl⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,⟨w,rfl⟩,rfl⟩

theorem minor {R : Vertex n → Set P} (model : Model a b S (left : Edge n → Vertex n) right R) :
    HasMinor (project (graph a b) S) (Grid.gradient n) := by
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
  rw [Grid.gradient,diff,graph_project]
  refine BoxGrid.branchMinor _ _ _ _ R distinct model.apart model.live ?_ ?_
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


theorem extend (u : Bits (Place n)) : ∃ p : Bits (Vertex (2*n)),
    ∀ z : Place n, (z.1.val + z.2.val)%2 = 0 → p (point z) = u z := by
  let P := {z : Place n // (z.1.val + z.2.val)%2 = 0}
  let f : P → Vertex (2*n) := fun z ↦ point z.val
  have inj : Injective f := by
    intro i j eq
    obtain ⟨x,y⟩ := site_separate (Nat.le_of_lt_succ i.val.1.isLt) (Nat.le_of_lt_succ i.val.2.isLt)
      i.property (Nat.le_of_lt_succ j.val.1.isLt) (Nat.le_of_lt_succ j.val.2.isLt) j.property eq
    exact Subtype.ext (Prod.ext (Fin.ext x) (Fin.ext y))
  refine ⟨Function.extend f (fun z ↦ u z.val) 0,?_⟩
  intro z hz
  exact inj.extend_apply (fun z ↦ u z.val) 0 ⟨z,hz⟩

theorem balance {m n : ℕ} (wide : 8*m < n) :
    Prune.Thin (Grid.gradient (2*n)) (Grid.gradient m) := by
  intro z
  obtain ⟨u,⟨H⟩,⟨V⟩⟩ := mesh (z ∘ labels) wide
  obtain ⟨p,lift⟩ := extend u
  let S := {e | difference (2*n) p e = z e}
  have selected (e : Tile n) (ok : fitted (z ∘ labels) u e) : labels e ∈ S := by
    have c := lift (corner e) (by
      simp [corner,edgeCoord]; split_ifs <;> omega)
    have s := lift (middle e) (by simp [middle,midCoord]; omega)
    have eq : p (point (corner e)) + p (point (middle e)) = z (labels e) := by
      rw [c,s]
      exact (fitted_iff _ _ _).mp ok
    change difference (2*n) p (labels e) = z (labels e)
    rw [show difference (2*n) p (labels e) = p (left (labels e)) + p (right (labels e)) from
      GridBasis.value _ _]
    rcases link_spec e with ⟨l,r⟩|⟨l,r⟩
    · rwa [l,r]
    rwa [l,r,add_comm]
  let F : Placement (z ∘ labels) u left right S :=
    ⟨site n,site_separate,fun e ok ↦ ⟨labels e,selected e ok,link_spec e⟩⟩
  refine ⟨S,⟨_,⟨p,rfl⟩,fun _ h ↦ h⟩,?_⟩
  rw [grid_eq_graph]
  exact minor (F.model H V)

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3
