import GeneralDeltaChallenges.HeightTests
import GeneralDeltaIP.ThinTransport.Results

/-! # Reading a height presentation in any basis of the equations -/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Gain

theorem view_of_fit {n k q : ℕ} {H : Option ℕ} {U : Matrix (Fin k) (Fin n) ℤ}
    (fit : Fits (views q H) U) :
    ∃ D : Atlas n, D.Valid ∧ D.Presents U univ ∧ D.G.Pack univ q ∧
      ∀ h, H = some h → D.Bounded univ h := by
  obtain ⟨_,T,D,eq,valid,pres,pack,bound⟩ := fit
  refine ⟨D,valid,fun x hx ↦ ?_,pack,bound⟩
  rw [← pres x hx]
  exact ⟨real_kernel_mono eq.le,real_kernel_mono eq.ge⟩

end GroupOptimization.GeneralDeltaIP.Terrain
