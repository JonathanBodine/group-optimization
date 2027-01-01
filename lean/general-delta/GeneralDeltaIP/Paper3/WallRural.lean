import GeneralDeltaIP.TorsoTrim.Results
import GeneralDeltaIP.TorsoCore.Results
import GeneralDeltaIP.Paper3.WallLinkage
import GeneralDeltaIP.Paper3.WallDiskAll
import GeneralDeltaIP.Paper3.WallVertex
import GeneralDeltaIP.Paper3.WallPack

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations WallGraph Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall Tracks
open scoped Classical


theorem Flap.divide {E V : Type} [Fintype E] [Fintype V] {a b : E → V}
    {H : Set E} {A : Set V} {p : Fin 4 → V} (sub : vertices a b H ⊆ A)
    (inj : Function.Injective p) (inside : Set.range p ⊆ A)
    (flat : Torso.Uncrossed a b H A p) : Flap.Division a b H p := by
  obtain ⟨Z,cornerSub,bounds,small,four⟩ := Torso.reduce a b H A _ inside
  have fit : Rural.Fit Prod.fst Prod.snd (Torso.roads a b H A Z) Z p := by
    refine ⟨?_,inj,cornerSub,four,Torso.preserve a b H A Z p bounds small flat⟩
    rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · exact he.1
    exact he.2.1
  obtain ⟨t,c⟩ := Flap.color sub Z
  refine ⟨t,Flap.incidence fit ?_,?_,c.overlap⟩
  · intro S hs
    obtain ⟨inZ,size,_,pair⟩ := c.data small hs
    exact ⟨inZ,size,fun x hx y hy ne ↦ ⟨(x,y),pair x hx y hy ne,.inl ⟨rfl,rfl⟩⟩⟩
  intro S hs
  obtain ⟨inZ,size,_,_⟩ := c.data small hs
  exact ⟨c.exactBoundary small cornerSub four hs,size,Flap.linkage bounds small four inZ size,
    c.internal hs⟩

theorem ruralDivision : RuralDivision := by
  rintro h high ⟨k,rfl⟩ E V _ _ a b W no
  obtain ⟨exist,onRim,unique⟩ := shortCorners (k+k+1) (by omega) (by omega)
  choose v hv using fun j ↦ (exist j).exists
  let p := fun j ↦ W.nodes (.inl (v j))
  have distinct : Function.Injective p := by
    intro j i eq
    have same := Sum.inl.inj (W.vertices eq)
    exact unique j i (v i) (same ▸ hv j) (hv i)
  have cornerAt (j) : endPoint W j (p j) := ⟨v j,hv j,rfl⟩
  refine ⟨p,distinct,cornerAt,Flap.divide (A := yard W ∅) ?_ distinct ?_ ?_⟩
  · rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · exact he.1
    exact he.2
  · rintro _ ⟨j,rfl⟩
    exact .inl ⟨.inl (v j),onRim _ _ (hv j),rfl⟩
  intro S hs T ht ts tt dis i j l m ij jl lm si tj sl tm
  have ei : i = 0 := by omega
  have ej : j = 1 := by omega
  have el : l = 2 := by omega
  have em : m = 3 := by omega
  subst i j l m
  exact no ⟨S,hs,T,ht,dis,⟨ts.more (Set.subset_univ _),⟨_,si,cornerAt 0⟩,_,sl,cornerAt 2⟩,
    tt.more (Set.subset_univ _),⟨_,tj,cornerAt 1⟩,_,tm,cornerAt 3⟩

theorem flatDividingWalls : FlatDividingWalls := ⟨vertexWall,flatPacking,ruralDivision⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
