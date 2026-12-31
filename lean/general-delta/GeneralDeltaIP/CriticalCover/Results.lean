import GeneralDeltaIP.CriticalCover.Extend
import GeneralDeltaIP.HeightSeparation.Results

/-! # Covering all critical vertices by boundedly many short height intervals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open CutSystem

theorem coverReduction : CoverReduction := by
  intro spacing q L
  obtain ⟨C, pos, separate⟩ := heightSeparation (2*q+1)
  let r := C * (4*((L : ℝ)+1))
  have pr : 0 < r := by unfold r; positivity
  refine ⟨2*r + C*(2*r), C, by positivity, pos, ?_⟩
  intro G V I _ _ _ _ _ card D test H _ S w ok nn locality
  obtain ⟨A, sep, cover⟩ := net D S w pr
  have small : A.card ≤ 2*q := by
    apply bounded (L := L) (spacing card D test) _ pos sep
    intro B size
    obtain ⟨u, box, gap⟩ := separate S w nn B size
    exact ⟨_, weighted ok nn locality box, gap⟩
  obtain ⟨u, box, gap⟩ := separate S w nn A (by omega)
  refine ⟨_,A,weighted ok nn locality box, small, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,dist⟩ := cover x hx
    exact ⟨y,hy,((dist_height nn box x y).trans dist).trans (by
      linarith [mul_pos pos pr])⟩
  · exact fun _ _ imp ↦ (comparable ok nn box imp).2
  exact fun _ _ hx hy ↦ extend_height nn pos cover (dist_height nn box) gap hx hy

end GroupOptimization.GeneralDeltaIP.Packing
