import GeneralDeltaIP.Paper3.WallFlaps
import GeneralDeltaChallenges.Paper3WallRural

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Flap

open Binary Relations WallGraph Torso Function
open scoped Classical

/-! ## The intersection and corner terms in the flap boundary -/

variable {E V : Type} {a b : E → V} {H : Set E} {A Z T S K : Set V}
    {t : E → Set V} {x y : V} {e f : E}

theorem Coloring.common (c : Coloring a b H A Z t) (he : e ∈ H) (hf : f ∈ H)
    (i : meets a b e x) (j : meets a b f x) (ne : t e ≠ t f) : x ∈ Z := by
  by_contra outside
  obtain ⟨T,R,hx⟩ := regionAt
    (show x ∈ A \ Z from ⟨c.ends (touch.mpr ⟨e,he,i⟩),outside⟩) a b H
  exact ne ((c.ofOutside he i R hx).trans (c.ofOutside hf j R hx).symm)

theorem Coloring.overlap (c : Coloring a b H A Z t) (S T : Set V) (ne : S ≠ T) :
    vertices a b (H ∩ t ⁻¹' {S}) ∩ vertices a b (H ∩ t ⁻¹' {T}) ⊆ S ∩ T := by
  intro x h
  obtain ⟨e,⟨he,es⟩,i⟩ := touch.mp h.1
  obtain ⟨f,⟨hf,ft⟩,j⟩ := touch.mp h.2
  change t e = S at es
  change t f = T at ft
  subst S T
  have hx := c.common he hf i j ne
  exact ⟨c.retained he hx i,c.retained hf hx j⟩

theorem roadFlip (r : (x,y) ∈ roads a b H A Z) : (y,x) ∈ roads a b H A Z := by
  obtain ⟨l,r,ne,via⟩ := r
  refine ⟨r,l,Ne.symm ne,?_⟩
  rcases via with h|⟨T,R,l,r⟩
  · exact .inl h.flip
  exact .inr ⟨T,R,r,l⟩

theorem onRoad (r : Adj Prod.fst Prod.snd (roads a b H A Z) x y) : (x,y) ∈ roads a b H A Z := by
  obtain ⟨⟨u,v⟩,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := r
  · exact h
  exact roadFlip h

theorem Coloring.road (c : Coloring a b H A Z t) (r : (x,y) ∈ roads a b H A Z) :
    ∃ e ∈ H, meets a b e x ∧ y ∈ t e := by
  rcases r.2.2.2 with ⟨e,he,ends⟩ | ⟨T,R,⟨_,u,hu,next⟩,hy⟩
  · exact ⟨e,he,ends.imp And.left And.right,
      c.retained he r.2.1 (ends.symm.imp And.left And.right)⟩
  obtain ⟨e,he,ends⟩ := next
  refine ⟨e,he,ends.symm.imp And.left And.right,?_⟩
  rwa [c.ofOutside he (ends.imp And.left And.right) R hu]

theorem Coloring.exactBoundary [Fintype V] (c : Coloring a b H A Z t)
    (small : Small a b H A Z) (corners : K ⊆ Z)
    (four : Four Prod.fst Prod.snd (roads a b H A Z) Z K)
    (hs : S ∈ t '' H) : Flap.boundary a b H K (H ∩ t ⁻¹' {S}) = S := by
  apply Set.Subset.antisymm
  · rintro v ⟨hv,h⟩
    obtain ⟨e,⟨he,eq⟩,i⟩ := touch.mp hv
    change t e = S at eq
    subst S
    refine c.retained he ?_ i
    rcases h with corner|outside
    · exact corners corner
    obtain ⟨f,⟨hf,out⟩,j⟩ := touch.mp outside
    exact c.common he hf i j (fun h ↦ out ⟨hf,h.symm⟩)
  obtain ⟨sub,bound,used,_⟩ := c.data small hs
  intro v hv
  refine ⟨used hv,?_⟩
  by_cases corner : v ∈ K
  · exact .inl corner
  right
  by_contra missing
  have big := four {v} (Set.singleton_subset_iff.mpr ⟨sub hv,corner⟩) (Set.singleton_nonempty v)
  have inc : fringe Prod.fst Prod.snd (roads a b H A Z) (Z \ {v}) {v} ⊆ S := by
    rintro y ⟨_,_,rfl,edge⟩
    obtain ⟨e,he,i,hy⟩ := c.road (onRoad edge)
    have eq : t e = S := by
      by_contra ne
      exact missing (touch.mpr ⟨e,⟨he,fun h ↦ ne h.2⟩,i⟩)
    exact eq ▸ hy
  exact (by decide : ¬ 4 ≤ 3) (big.trans ((Set.ncard_le_ncard inc).trans bound))

end GroupOptimization.GeneralDeltaIP.Paper.S3.Flap
