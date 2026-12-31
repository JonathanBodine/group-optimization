import GeneralDeltaChallenges.TorsoCore
import GeneralDeltaIP.TorsoLift.Results
import GeneralDeltaIP.TorsoTrim.Results

/-! # Passing the cross obstruction to the reduced graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

theorem preserve : Preserve := by
  intro E V _ n a b H A Z p sub small no S s T t left right dis i j k l ij jk kl u v x y
  obtain ⟨asub,_,al⟩ := lift a b H A Z S sub s left
  obtain ⟨bsub,_,bl⟩ := lift a b H A Z T sub t right
  exact no _ asub _ bsub al bl (apart a b H A Z S T small s t dis) i j k l ij jk kl
    (Or.inl u) (Or.inl v) (Or.inl x) (Or.inl y)

theorem extract : Extract := by
  intro E V _ G o h W p data
  have sub : outline W ⊆ {o}ᶜ := Set.image_subset_range _ _ |>.trans data.inside
  obtain ⟨Z,K,inside,small,four⟩ :=
    reduce G.a G.b (ordinary G o) {o}ᶜ (Set.range p) (data.wall.trans sub)
  exact ⟨Z,K,inside,small,four,preserve _ _ _ _ Z p inside small data.flat⟩

end GroupOptimization.GeneralDeltaIP.Torso
