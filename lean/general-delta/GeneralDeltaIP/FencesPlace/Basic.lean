import GeneralDeltaChallenges.FencesSetup
import GeneralDeltaIP.RoomsRect.Results
import GeneralDeltaIP.FencesBanks.Results
import GeneralDeltaIP.FencesAssign.Results
import GeneralDeltaIP.FencesShore.Results
import GeneralDeltaIP.FencesOpen.Results
import GeneralDeltaIP.FencesLast.Results

/-! # Assembling the level alternative with all high vertices as contacts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Terrace

variable {E V I J : Type} {h n m k r l i j : ℕ} {a b : E → V} {H : Set E}
  {A B C D X Y Z U S T : Set V} {R : ℕ → Set V} {o : V} {G : Scene E V}
  {f : V → ℕ} {P : ℕ → ℕ → Set V}

theorem assign : Assign := assign_of banks difference

theorem place_of (attach : Pin) : Place := by
  intro E V _ _ n k N G o P X R cfg big
  have ends : vertices G.a G.b (Torso.ordinary G o) ⊆ {o}ᶜ := by
    rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact hi.2.1
    exact hi.2.2
  obtain ⟨f,lev⟩ := assign cfg.chain (by omega) ends
  have grid : Tiers.Square G.a G.b (Torso.ordinary G o) (area P n) k := by
    apply Tiers.transfer (Rooms.square cfg.grid 0 0 k (by simpa using cfg.size) (by simpa using cfg.size))
    · rintro v ⟨i,j,_,hi,_,hj,hv⟩
      have sz := cfg.size
      exact ⟨i,j,by omega,by omega,by omega,by omega,hv⟩
    exact fun _ _ _ _ _ ↦ id
  obtain ⟨j,p,cut,roots⟩ := shore lev
  obtain ⟨model,sub⟩ := attach cfg.grid cfg.chain.high cfg.top
  obtain ⟨t,D,paths,top⟩ := cfg.routes
  obtain ⟨route,rows,outer,touch⟩ := openPart lev (Set.range t)
  refine ⟨_,wide lev (by omega) cfg.width grid,n,big,V,inferInstance,j,G,p,_,
    avoid G.a G.b (Torso.ordinary G o) (area P n) (Set.range t),{o}ᶜ,f,o,t,pinned P o,
    rfl,cut,fun e he ↦ he.1.1,by simp,route,rows,⟨?_,roots,fun i hi ↦ outer i hi.1⟩,
    fun e he ↦ he.2,model,rfl,top,?_,?_,last lev cfg.chain.high paths⟩
  · intro w hw
    rcases cfg.rim hw with ho|h
    · exact Or.inl ho
    exact Or.inr ⟨cfg.chain.low h,lev.start w h⟩
  · intro i w hw
    rcases sub (Set.mem_iUnion.mpr ⟨i,hw⟩) with eq|h
    · subst w
      exact le_of_eq (lev.off _ (by simp)).symm
    exact le_of_eq (lev.endAt w h).symm
  exact fun w hw ↦ touch ⟨hw.1,sub hw.2⟩

end GroupOptimization.GeneralDeltaIP.Fences
