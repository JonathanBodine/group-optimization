import TrimodularIP.Rounding.ZeroPair

/-! # Primitive witnesses retain the entire site trace in Appendix A.4 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Neighbors

open Circuits Sites Sites.Clique Finset Function Representatives Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι}
  {a v x : ι → ℤ}

theorem primitivePair (hv : UnitSpace V) (he : Excludes V m) (ha : Shade V m 0 a)
    (hx : ConePoint V x) (hz : x (m 0) = 0) (ht : a ⬝ᵥ x = 2) :
    ∃ p, Circuit V p ∧ 0 ≤ p ∧ p (m 0) = 0 ∧
      (∀ s, a s ≠ 0 → p s = x s) ∧ a ⬝ᵥ p = 2 := by
  have hw : weight m x = 2 := by rwa [ha.eval hx.1,hz,mul_zero,sub_zero] at ht
  obtain ⟨p,hp,hn,hpos,hr⟩ := peel_mark hv hx (by omega : 0 < weight m x)
  have hleft := weight_nonneg m hr.2
  have h₁ := (he _ hp hn).1
  rw [weight_sub,hw] at hleft
  have hw' : weight m p = 2 := by omega
  have hz' : p (m 0) = 0 := by
    have h : 0 ≤ (x - p) (m 0) := hr.2 _
    rw [Pi.sub_apply,hz] at h
    have : 0 ≤ p (m 0) := hn _
    omega
  refine ⟨p,hp,hn,hz',fun s hs ↦ ?_,by rw [ha.eval hp.elementary.mem,hw',hz'];norm_num⟩
  have hu := ha.vanish hr (by rw [weight_sub,hw,hw',Pi.sub_apply,hz,hz'];decide) s hs
  exact (sub_eq_zero.mp hu).symm

end GroupOptimization.TrimodularIP.Neighbors
