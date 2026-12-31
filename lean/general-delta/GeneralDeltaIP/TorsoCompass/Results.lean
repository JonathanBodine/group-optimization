import GeneralDeltaChallenges.TorsoCore
import GeneralDeltaIP.SceneryStart.Results
import GeneralDeltaIP.WallGraphRim.Results

/-! # The ordinary edges of a displayed compass -/

namespace GroupOptimization.GeneralDeltaIP.Torso

open Scenery WallGraph

theorem obtainCompass : Obtain := by
  rintro E _ U r ⟨J,V,_,finV,i,a,b,o,P,inj,_,flat,reads⟩
  let : Nonempty V := ⟨o⟩
  obtain ⟨G,totalEq,rfl,rfl,graphEq,rimEq⟩ := fromDisplay U i a b _ inj reads
  obtain ⟨_,joint,h,large,tall,odd,W,rfl,no⟩ := flat
  have present : ∀ j, i j ∈ G.graph := by
    rw [graphEq]
    exact fun j ↦ Set.mem_range_self j
  let R : Drawing G.a G.b (ordinary G o) h :=
    ⟨W.d,W.nodes,i ∘ W.steps,W.vertices,inj.comp W.edges,
      fun j ↦ ⟨present _,W.sub j⟩,W.reads⟩
  obtain ⟨exist,onRim,unique⟩ := corners h large odd
  choose v hv using fun j ↦ (exist j).exists
  let p := fun j ↦ W.nodes (.inl (v j))
  have distinct : Function.Injective p := by
    intro j k eq
    have same := Sum.inl.inj (W.vertices eq)
    exact unique j k (v k) (same ▸ hv j) (hv k)
  have nontriv : Nontrivial V := ⟨p 0,p 1,distinct.ne (by decide)⟩
  have cornerAt (j) : endPoint W j (p j) := ⟨v j,hv j,rfl⟩
  have restrict (T : Set V) (tied : Tied G.a G.b (ordinary G o) T) :
      Tied (G.a ∘ i) (G.b ∘ i) Set.univ T := by
    intro x eq
    apply tied x
    rintro u hu w hw ⟨e,he,edge⟩
    obtain ⟨j,rfl⟩ := (show e ∈ Set.range i from graphEq ▸ he.1)
    exact eq u hu w hw ⟨j,Set.mem_univ _,edge⟩
  refine ⟨V,finV,nontriv,G,o,h,R,p,totalEq,tall,large,odd,?_,rimEq,?_,cornerAt,distinct,?_,?_⟩
  · intro x hx
    rcases endsInside _ _ _ h R (by omega) hx with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
    · exact he.2.1
    exact he.2.2
  · intro x eq
    apply joint x
    rintro u hu w hw ⟨j,_,edge⟩
    refine eq u hu w hw ⟨i j,⟨present _,?_⟩,edge⟩
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hu.1,hw.1⟩
    exact ⟨hw.1,hu.1⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨.inl (v j),onRim _ _ (hv j),rfl⟩
  intro S hs T ht ts tt dis j k l m jk kl lm sj tk sl tm
  have ej : j = 0 := by omega
  have ek : k = 1 := by omega
  have el : l = 2 := by omega
  have em : m = 3 := by omega
  subst j k l m
  exact no ⟨S,hs,T,ht,dis,⟨restrict S ts,⟨_,sj,cornerAt 0⟩,_,sl,cornerAt 2⟩,
    restrict T tt,⟨_,tk,cornerAt 1⟩,_,tm,cornerAt 3⟩

end GroupOptimization.GeneralDeltaIP.Torso
