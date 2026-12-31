import GeneralDeltaChallenges.WallSequence
import GeneralDeltaIP.WallCombine.Results
import GeneralDeltaIP.WallBound.Results

/-! # A distance bound from a large join under the requested thresholds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Device GroupOptimization.GeneralDeltaIP.Flag

variable {E M I : Type} {U : Space E} {V : Space M}
    {k h b i q n m : ℕ} {g : ℕ → ℕ}

theorem exclusion : Exclusion := by
  intro crossing D p g large five mono pos
  have cfg : Settings D p g := ⟨large,five,mono,pos⟩
  choose cost width back using fun h ↦ twoCompressions (2*D) h g mono
  obtain ⟨H,n,find⟩ := crossing D p g cfg width
  obtain ⟨a,small⟩ := patchBound D p g cfg n
  refine ⟨max a ((range (H+1)).sup cost),?_⟩
  intro E _ L cap cuts left right
  have test : Test D p g L := ⟨cap,cuts,left,right⟩
  by_cases grid : Patch (modTwo L) n
  · obtain ⟨h,le,M,I,_,_,V,Z,one,two,join⟩ := find L test grid
    obtain ⟨flags,k⟩ := cappedFlags D L (rho_le_iff.mp cap)
    have good : nonregularity (modTwo L) ≤ 2*D :=
      flags.trans (k.trans (Nat.sub_le _ _))
    refine le_max_of_le_right ((back h _ V Z good cuts one two join).trans ?_)
    exact Finset.le_sup (f := cost) (mem_range.mpr (Nat.lt_succ_of_le le))
  exact le_max_of_le_left (small L test grid)

end GroupOptimization.GeneralDeltaIP.Wall
