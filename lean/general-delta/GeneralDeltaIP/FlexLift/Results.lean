import GeneralDeltaChallenges.Flexible
import GeneralDeltaIP.IntegralKernel.Results
import GeneralDeltaIP.InteriorStep.Scale
import GeneralDeltaIP.PartPinning.TU
import GeneralDeltaIP.PinLift.Results
import GeneralDeltaIP.RaiseSheet.Padding

/-! # Lifting on the support left by flexibility

Extend each restricted kernel vector by zero before rounding. Its
integer rounding is still zero outside the support, so the restricted
equations have cap one and admit the regular lifting theorem.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Gain RaiseSheet

theorem regularPart : RegularPart := by
  intro a d ε pos
  refine ⟨ε,pos,?_⟩
  intro N n h k r T W U e rank frame comp fit p x level
  exact ⟨x,level,fun _ eq ↦ eq,fun z _ hz ↦ (integralKernel U).mpr fit z hz⟩

private theorem regularSupport {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {y : Fin N → ℝ} (round : Roundable T y) (F : Finset (Fin N))
    (nz : ∀ i ∈ F, y i ≠ 0) : Fits TUFamily (restrictCols F T) := by
  apply (integralKernel _).mp
  intro x hx
  have within : Within (pad F x) y := fun i hi ↦ off x i (fun mem ↦ nz i mem hi)
  have ker : realMatrix T *ᵥ pad F x = 0 := by
    rw [← restrict_real T (off x),show pad F x ∘ F.orderEmbOfFin rfl = x from funext (at_col x)]
    exact hx
  obtain ⟨z,hz,box⟩ := round _ within ker
  have zero : On F z := by
    intro i hi
    have bound := box i
    rw [off x i hi,Int.floor_zero,Int.ceil_zero] at bound
    exact le_antisymm bound.2 bound.1
  refine ⟨z ∘ F.orderEmbOfFin rfl,(restrict_int T zero).trans hz,fun j ↦ ?_⟩
  simpa only [at_col,Function.comp_apply] using box (F.orderEmbOfFin rfl j)

theorem flexLift : FlexLift := by
  intro P a d hd flex
  obtain ⟨ε,L,pos,hL,solve⟩ := regularLift a d hd
  obtain ⟨δ,hδ,move⟩ := flex ε pos
  refine ⟨δ,L*d.factorial,hδ,Nat.mul_pos hL (Nat.factorial_pos d),?_⟩
  intro N h r T W rank frame fit x p box ht hw
  have self : Component T T id :=
    ⟨Function.injective_id,fun _ hx ↦ hx,fun _ _ _ hy _ ↦ hy⟩
  rw [← realGain_scale] at hw
  obtain ⟨y,⟨load,yt,yw⟩,_,round⟩ := move T W T id rank frame self fit _ x ⟨box,ht,hw⟩
  let F := univ.filter fun i ↦ y i ≠ 0
  have onF : On F y := fun i hi ↦ by simpa [F] using hi
  have reg := regularSupport (y := y) round F (fun i hi ↦ (mem_filter.mp hi).2)
  rw [realGain_scale] at yw
  obtain ⟨z,_,word,zt,zw⟩ := ClassRounds.support (P := TUFamily) solve hL frame
    ((gainRank_le ..).trans rank) reg y p onF load yt yw
  exact ⟨z,word,zt,zw⟩

end GroupOptimization.GeneralDeltaIP.Terrain
