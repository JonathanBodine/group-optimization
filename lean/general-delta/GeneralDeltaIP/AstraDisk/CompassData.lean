import GeneralDeltaChallenges.AstraDiskCompass
import GeneralDeltaIP.Paper3.WallRural

/-! # Obtaining an explicit division and recording the wall height -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Replication DeviceClique
open Paper.S3 Subdivision Tracks GroupOptimization.GeneralDeltaIP.Wall PortCut Perimeter Patchwork PotentialTable TableRegion
open scoped Classical

namespace Extraction

variable {E : Type} {h b : ℕ}

open WallGraph Compass

lemma reduced [Fintype E] {U : Space E} {m n : ℕ} (display : Displayed (@Spokes) U m)
    (le : n ≤ m) : Displayed (@Spokes) U n := by
  obtain ⟨J,W,j,w,i,a,b,o,P,inj,off,⟨sub,con,h,tall,big,odd,G,outline,no⟩,read⟩ := display
  exact ⟨J,W,j,w,i,a,b,o,P,inj,off,⟨sub,con,h,tall,le.trans_lt big,odd,G,outline,no⟩,read⟩

lemma rural [Fintype E] {U : Space E} {m : ℕ} (display : Displayed (@Spokes) U m) :
    ∃ h ≥ m, Rural U h := by
  obtain ⟨J,W,j,w,i,a,b,o,P,inj,off,⟨sub,con,h,tall,big,odd,G,eq,no⟩,read⟩ := display
  cases h with
  | zero => omega
  | succ h =>
    obtain ⟨exist,onRim,unique⟩ := shortCorners (h+1) (by omega) odd
    choose v hv using fun j ↦ (exist j).exists
    let p := fun j ↦ G.nodes (.inl (v j))
    have distinct : Injective p := by
      intro j i eq
      have same := Sum.inl.inj (G.vertices eq)
      exact unique j i (v i) (same ▸ hv j) (hv i)
    have cornerAt (j) : endPoint G j (p j) := ⟨v j,hv j,rfl⟩
    refine ⟨h,by omega,by omega,⟨h/2,by omega⟩,J,W,j,w,i,a,b,o,P,inj,off,read,con,G,eq,no,
      p,distinct,cornerAt,Flap.divide (A := {o}ᶜ) ?_ distinct ?_ ?_⟩
    · rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
      · exact he.1
      exact he.2
    · rintro _ ⟨j,rfl⟩
      exact sub (eq.le ⟨.inl (v j),onRim _ _ (hv j),rfl⟩)
    intro S hs T ht ts tt dis i j l m ij jl lm si tj sl tm
    have ei : i = 0 := by omega
    have ej : j = 1 := by omega
    have el : l = 2 := by omega
    have em : m = 3 := by omega
    subst i j l m
    exact no ⟨S,hs,T,ht,dis,⟨ts.more (Set.subset_univ _),⟨_,si,cornerAt 0⟩,_,sl,cornerAt 2⟩,
      tt.more (Set.subset_univ _),⟨_,tj,cornerAt 1⟩,_,tm,cornerAt 3⟩

lemma Rural.displayed [Fintype E] {U : Space E} {m : ℕ}
    (hight : 4 ≤ h) (le : m ≤ h) (d : Rural U h) : Displayed (@Spokes) U m := by
  obtain ⟨_,ev,J,W,j,w,i,a,b,o,P,inj,off,read,con,G,eq,no,_⟩ := d
  refine ⟨J,W,j,w,i,a,b,o,P,inj,off,⟨?_,con,h+1,by omega,by omega,?_,G,eq,no⟩,read⟩
  · rintro v l (rfl : v = o)
    exact off l
  obtain ⟨m,rfl⟩ := ev
  omega

end Extraction

end GroupOptimization.GeneralDeltaIP.Astra.Disk
