import GeneralDeltaChallenges.WallRegionFit
import GeneralDeltaIP.WallRegionPlace.Results

/-! # Placing the rectangle in a prescribed square -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

theorem fitting : Fitting := by
  intro r a b n t room' enough
  obtain ⟨xa,xb,ya,yb⟩ := room'
  let x := a + (a+b)%2
  have mm : a ≤ x ∧ x ≤ a+1 ∧ (x+b)%2 = 0 := by unfold x; omega
  obtain ⟨p,l,pl⟩ := place r (12*t) x b (by omega) (by omega) (by omega) (by omega) mm.2.2
  refine ⟨x,b,p,l,pl,?_,?_⟩
  · intro P h
    simp only [square,Set.mem_ofPred_eq]
    simp only [middleBox,square,Set.mem_ofPred_eq] at h
    omega
  rintro _ ⟨P,rfl⟩
  obtain ⟨_,_,_,_,_,_⟩ := (wallPoints _).1 P
  simp only [square,Set.mem_ofPred_eq,pl.column,pl.level]
  omega

end GroupOptimization.GeneralDeltaIP.WallRegion
