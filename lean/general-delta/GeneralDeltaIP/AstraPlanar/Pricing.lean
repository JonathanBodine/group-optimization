import GeneralDeltaIP.AstraPlanar.Gauge
import GeneralDeltaIP.AstraPlanar.Least

/-! # Exact reconstruction with the prices of Appendix G -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical
namespace Mesh
variable {p m : ℕ} {x : Arc p m → ℤ}

theorem pricing : Pricing := by
  intro p m V hv norm S s
  obtain ⟨⟨H,h,b⟩,low⟩ := meshPricing hv S s
  simp only [norm,sub_zero] at low b
  obtain ⟨hx,hs⟩ := wire_binary s h
  constructor
  · exact ⟨_,hx,hs,by rw [horizontal_value V hx,value_eq,b]⟩
  · intro y hy sy
    have n := (boundary hy).2
    rw [sy] at n
    obtain ⟨K,g,rfl⟩ := (gridFlows y s).mp ⟨hy.1,n⟩
    rw [horizontal_value V hy,value_eq]
    exact Int.cast_le.mpr (low K g)

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar
