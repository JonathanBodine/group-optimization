import GeneralDeltaIP.Paper3.MengerCode

/-! # A uniform directed Menger routine for cut improvement -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Menger

open GroupSFM GroupSFM.Machine
open scoped Classical

def routine : Routine where
  flag := flag
  A := A
  B := B
  D := D
  pack := pack
  split := split
  flagCode := by
    intro Ω E n m G X Y _ bound graph first last
    exact feasibleCode (routeCode (bound.add (Run.one E)) graph first last)
  aCode := by
    intro Ω E n m G X Y size bound graph first last
    have r := routeCode (bound.add (Run.one E)) graph first last
    have a := neighborsCode r (testCode r)
    refine size.mask fun F l hx ↦ ?_
    exact ((a.pull l).mem (i := fun i ↦ loc (m i.1 + 1) i.2) hx).iff
      fun _ ↦ by rw [Set.mem_toFinset]; rfl
  bCode := by
    intro Ω E n m G X Y size bound graph first last
    have b := testCode (routeCode (bound.add (Run.one E)) graph first last)
    refine size.mask fun F l hx ↦ ?_
    exact ((b.pull l).mem (i := fun i ↦ loc (m i.1 + 1) i.2) hx).neg.iff
      fun _ ↦ by rw [Set.mem_toFinset]; rfl
  dCode := by
    intro Ω E n m G X Y size bound graph first last
    have count := bound.add (Run.one E)
    have f := sweepCode (routeCode count graph first last)
    refine count.vec fun F l hz ↦ ?_
    exact basinCode (size.pull l) (f.pull l) hz

theorem uniformMenger : UniformMenger := ⟨routine⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Menger
