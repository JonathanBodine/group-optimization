import GeneralDeltaChallenges.BrickSupply
import GeneralDeltaIP.BrickModel.Results
import GeneralDeltaIP.BrickSizes.Results
import GeneralDeltaIP.DeviceCliqueLimit.Results
import GeneralDeltaIP.BlockWidthRestrict.Results

/-! # The graph on marked coordinates of a protected rectangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

open PartialDevice Device DeviceClique Compass

theorem produce : Produce := by
  intro p h large
  obtain ⟨n,bound⟩ := graphLimit p h large
  refine ⟨n,?_⟩
  intro I E _ _ U R i B r d j g cover lack mono control high many' reg inj exact'
  obtain ⟨M,mi,L,t,s,f,model⟩ := quotientModel R r d j high reg inj exact'
  obtain ⟨W,dist,minor⟩ := cover.minor
  have small := sizes U R L i B h r d j t s f g cover model inj mono control many'
  refine ⟨M,mi,L,t,s,f,model,
    bound U W R L _ lack dist minor model.polarity model.shows.realized,small,?_⟩
  intro X sub
  exact BlockWidth.onPieces _ _ _ _ model.clean model.shows X _ fun c hc ↦ small c (sub hc)

theorem takeRegion : Take := by
  intro Q I E M _ _ _ U R L i B h b w r d j t s f cover model X sub select
  have off : Disjoint (t ⁻¹' X) B := Set.disjoint_left.mpr fun a ha hb ↦
    Set.disjoint_left.mp (sub (show t a ∈ X from ha)) (show a ∈ fiber t (t a) from rfl) hb
  obtain ⟨W,Z,pol,cost,agr⟩ := cover.inside _ off
  refine ⟨E,M,E,inferInstance,inferInstance,inferInstance,R,L,i,t,s,f,X,cover.embedding,
    ⟨W,Z,pol,cost.trans (le_max_left _ _),agr⟩,model.polarity,model.clean,model.shows,?_⟩
  obtain ⟨J,V,ji,vi,a,z,l,A,P,D,eq,region,small,geometry⟩ := select
  exact ⟨J,V,ji,vi,a,z,l,A,P,D,eq,region,small.trans (le_max_right _ _),geometry⟩

end GroupOptimization.GeneralDeltaIP.Brick
