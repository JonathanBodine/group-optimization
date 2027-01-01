import GeneralDeltaIP.AstraDisk.WallPanels
import GeneralDeltaIP.AstraDisk.CompassData
import GeneralDeltaIP.Paper3.WallReduction

/-! # Uniform widths and fixed polarity at the first wall compression -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Replication DeviceClique
open Paper.S3 Subdivision Tracks GroupOptimization.GeneralDeltaIP.Wall PortCut Perimeter Patchwork PotentialTable TableRegion
open scoped Classical

namespace Extraction

variable {E : Type} {h b : ℕ}

open Compass WallGraph WallReduction

lemma First.lower [Fintype E] {U : Space E} {flip : Bool} {m q : ℕ}
    (first : First U flip b m) (le : q ≤ m) : First U flip b q := by
  obtain ⟨I,i,T,V,h,w,k,c,r⟩ := first
  exact ⟨I,i,T,V,h,w.lower le,k,le.trans c,r⟩

lemma get [Fintype E] {U : Space E} {m n : ℕ} (found : Found (@Spokes) U h (max m n))
    (finish : ∀ {E : Type} [Fintype E] (V : Space E), Displayed (@Spokes) V n →
      demand h m < branchWidth V) : ∃ flip, First U flip h m := by
  obtain ⟨I,i,T,V,first,edit,display⟩ := realize (@Spokes) U h _ found
  obtain ⟨q,large,witness⟩ := rural (reduced display (le_max_left ..))
  have big := finish V (reduced display (le_max_right ..))
  obtain ⟨X,Z,pol,cost,raw⟩ := WallInputs.stepCompress first
  have near := Grid.nearbyWidth V T
  rw [distance_comm] at near
  unfold demand at big
  have width : WideRound X T h m := makeRound cost raw (by omega)
  rcases pol with rfl|rfl
  · exact ⟨false,I,i,T,V,q,width,edit,large,witness⟩
  exact ⟨true,I,i,T,V,q,width,edit,large,witness⟩

lemma uniform (p a b : ℕ) (large : 5 ≤ p) :
    ∃ h : ℕ, ∀ m : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ {E : Type} [Fintype E] (U : Space E),
      Lacks p U → Input U a b n → ∃ flip, First U flip h m := by
  obtain ⟨h,find⟩ := Extraction.find p a b (by omega)
  refine ⟨h,?_⟩
  intro m
  obtain ⟨r,finish⟩ := WallRim.second m (3 + 3*demand h m)
  obtain ⟨n₀,obtain₀⟩ := find (max m r)
  refine ⟨n₀,?_⟩
  intro n size E _ U lacks input
  apply get (obtain₀ n size U lacks input)
  intro E _ V display
  obtain ⟨I,i,W,S,comp,inside,_⟩ := finish V display
  have big := inside.trans_le (branchWidth_project_le W S)
  have bound := outputs comp
  omega

end Extraction

theorem findCompass : FindCompass := by
  intro p a b large E _ U side lacks given grow
  obtain ⟨B,works⟩ := Extraction.uniform p a b large
  have many (m N : ℕ) : ∃ i ≥ N, ∃ flip, Extraction.First (U i) flip B m := by
    obtain ⟨n₀,run⟩ := works m
    obtain ⟨i,hi⟩ := grow n₀
    let j := max N i
    exact ⟨j,le_max_left _ _,run _ (hi j (le_max_right _ _)) _ (lacks j) (given j)⟩
  obtain ⟨flip,same⟩ := WallReduction.constantChoice (fun f i m ↦ Extraction.First (U i) f B m)
    (fun _ _ _ _ le h ↦ h.lower le) many
  choose pick bound good using same
  let s : ℕ → ℕ := Nat.rec (pick 0 0) (fun m i ↦ pick (m+1) (i+1))
  refine ⟨s,flip,B,strictMono_nat_of_lt_succ (fun i ↦ bound (i+1) (s i+1)),?_⟩
  rintro (_|m)
  · exact good 0 0
  exact good (m+1) (s m+1)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
