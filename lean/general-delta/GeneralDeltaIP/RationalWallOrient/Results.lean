import GeneralDeltaIP.RationalWallFull.Results
import GeneralDeltaIP.RationalWallSigns.Results

/-! # Arbitrarily oriented steps in the localization theorem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

open Wall

theorem oriented : Oriented := by
  intro d p hd hp
  obtain ⟨a,b,c,r₀,ha,hb,hc,ht,loc⟩ := localization d p hd hp
  refine ⟨a,b,c,r₀,ha,hb,hc,ht,?_⟩
  intro r tall D F _ L s hL exactSteps excl
  let σ : F ⊕ Steps D → Bool := Sum.elim (fun _ ↦ false) s
  obtain ⟨cap,red⟩ := reorient σ L
  have sq : (turn s).comp (turn s) = LinearMap.id := by
    ext x e
    cases h : s e <;> simp [turn,h]
  have commute : (read ℚ (@Sum.inr F (Steps D))).comp (turn σ) =
      (turn s).comp (read ℚ Sum.inr) := rfl
  rw [← red]
  refine loc r tall D trivial _ ⟨?_,?_,by rwa [red]⟩
  · rwa [rho,cap]
  change (L.map (turn σ)).map (read ℚ Sum.inr) = _
  rw [← Submodule.map_comp,commute,Submodule.map_comp]
  change (copies L Sum.inr).map (turn s) = _
  rw [exactSteps,signed,← Submodule.map_comp,sq,Submodule.map_id]

end GroupOptimization.GeneralDeltaIP.RationalWall
