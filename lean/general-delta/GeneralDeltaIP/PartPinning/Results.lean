import GeneralDeltaIP.PartPinning.TU
import GeneralDeltaIP.ClassReduction.Results
import GeneralDeltaIP.PinLift.Results

/-! # Splitting after bounded pinning of supports of maximum partitions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical
open LocalStep SignedCopies

theorem pinnedReduction : PinnedReduction := by
  intro P a d closed choose
  apply classReduction P a d closed
  intro c
  obtain ⟨Q, ⟨k, pin⟩, solver⟩ := choose c
  obtain ⟨ε,L,hε,hL,round⟩ := pinReduction Q a d k solver
  refine ⟨ε,L,hε,hL,?_⟩
  intro N h r T W hr stack fits z hz _ m f part s b p hs hc hb he
  let F := unionSupport f (active s)
  let x := weighted f s b
  let σ := fun j ↦ direction (SignedUnion f s j)
  have units : ∀ j, |σ j| = 1 := fun _ ↦ SignedCopies.unit _
  have coord := fun {j} (hj : j ∈ F) ↦ coordinate part.toPartition hz hs hb hj
  have off : On F x := supported f s b
  have supp : On F (fun j ↦ |x j|) := fun j hj ↦ abs_eq_zero.mpr (off j hj)
  have box (j) : 0 ≤ |x j| ∧ |x j| ≤ ε := by
    refine ⟨abs_nonneg _,?_⟩
    by_cases hj : j ∈ F
    · exact (coord hj).2.1
    rw [off j hj,abs_zero]
    exact hε.le
  have restore : (fun j ↦ (σ j : ℝ) * |x j|) = x := by
    funext j
    by_cases hj : j ∈ F
    · exact (coord hj).2.2
    rw [off j hj,abs_zero,mul_zero]
  obtain ⟨S,size,reg⟩ := pin T fits z hz f part (active s) hc
  have frame : Frame (orient T σ) (orient W σ) d := stack.reorient units
  obtain ⟨y,hy,word,yt,yw⟩ := round _ _ frame F S size ((gainRank_le ..).trans hr) (reg σ units)
    (fun j ↦ |x j|) p supp box
    (by rw [real_orient_mul,restore]; exact weighted_kernel part.toPartition s b)
    (by rw [real_orient_mul,restore]; exact (weighted_reading W f s b).trans he)
  rw [orient_mul] at yt yw
  refine ⟨_,yt,yw,fun j ↦ conform ?_⟩
  rw [Int.natCast_natAbs]
  by_cases hj : j ∈ F
  · rw [(coord hj).1]
    have := word j
    omega
  rw [hy j (fun h ↦ hj (mem_sdiff.mp h).1)]
  exact ⟨le_rfl,abs_nonneg _⟩

theorem pinnedSplitting : PinnedSplitting := by
  intro P closed pin a d hd
  exact pinnedReduction P a d closed fun c ↦ ⟨_,pin c,regularLift a d hd⟩

end GroupOptimization.GeneralDeltaIP.Gain
