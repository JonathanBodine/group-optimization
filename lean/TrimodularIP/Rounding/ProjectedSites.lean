import TrimodularIP.Rounding.ProjectedCoordinate

/-! # Positive projected circuits read one, and every used site lifts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Neighbors

open Circuits Sites Sites.Clique Finset Function Representatives Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι}
  {a v x : ι → ℤ}

theorem positiveLift (hv : UnitSpace V) {q : ι → ℤ}
    (hq : Circuit (project V (zeroDomain V a)) q) (hp : 0 ≤ q) :
    ∃ p, Circuit V p ∧ 0 ≤ p ∧ hide (zeroDomain V a) p = q := by
  obtain ⟨y,hy,hn,_,hs⟩ := fullZero V a
  obtain ⟨p,hc,he,hu⟩ := nonnegativeLift hv hy hn (hs.symm ▸ hq :
    Circuit (project V (support y)) q)
  rw [hs] at he hu
  refine ⟨p,hc,fun i ↦ ?_,he⟩
  by_cases hi : i ∈ zeroDomain V a
  · exact hu i hi
  have e : p i = q i := by simpa [hi] using congrFun he i
  simpa [e] using hp i

theorem positiveHeight (hv : UnitSpace V) (ha : Shade V m 0 a)
    (hadj : ∀ j, j ≠ 0 → ∃ q, PairRay V m 0 j q) {q : ι → ℤ}
    (hq : Circuit (project V (zeroDomain V a)) q) (hp : 0 ≤ q) :
    a ⬝ᵥ q = 1 := by
  have hu : |a ⬝ᵥ q| ≤ 1 := form_bound (graph_unit hv ha hadj) hq ()
  have hub := (abs_le.mp hu).2
  have hn := dotProduct_nonneg_of_nonneg ha.pos hp
  suffices a ⬝ᵥ q ≠ 0 by omega
  intro he
  obtain ⟨p,hc,hnp,rfl⟩ := positiveLift hv hq hp
  apply hq.elementary.ne
  rw [← hide_realVec]
  apply hide_eq_zero.mpr
  have hz := visible (V := V) ha.pos (realVec p)
  rw [hide_realVec,realVec_dot,he,Int.cast_zero] at hz
  exact fun i hi ↦ ⟨_,hc.elementary.mem,fun j ↦ by simpa using hnp j,hz.symm,hi⟩

theorem siteLift (hv : UnitSpace V) (ha : Shade V m 0 a)
    (hadj : ∀ j, j ≠ 0 → ∃ q, PairRay V m 0 j q)
    (hx : ConePoint V x) (i : ι) (hi : a i ≠ 0) (hx' : x i ≠ 0) :
    a i = 1 ∧ ∃ p, ConePoint V p ∧ ∀ j, a j ≠ 0 → p j = if j = i then 1 else 0 := by
  let U := zeroDomain V a
  have off (j) (hj : a j ≠ 0) : j ∉ U := fun e ↦ hj (offZero ha.pos e)
  have hy : ConePoint (project V U) (hide U x) :=
    ⟨by rw [← hide_realVec];exact hide_mem U hx.1,hide_nonneg U hx.2⟩
  obtain ⟨q,hq,hp,h₁,_⟩ := hy.peel_at (unit_project hv U)
    (show hide U x i ≠ 0 from by rw [hide_of_notMem _ (off i hi)];exact hx')
  have hh := positiveHeight hv ha hadj hq hp
  have hai : a i = 1 := by
    have h := single_le_sum (f := fun j ↦ a j * q j)
      (fun j _ ↦ mul_nonneg (ha.pos j) (hp j)) (mem_univ i)
    rw [h₁,mul_one,← dotProduct,hh] at h
    have : 0 ≤ a i := ha.pos i
    omega
  have h₀ : ∑ j ∈ univ.erase i, a j * q j = 0 := by
    rw [dotProduct,← add_sum_erase _ _ (mem_univ i),h₁,hai] at hh
    omega
  obtain ⟨p,hc,hnp,he⟩ := positiveLift hv hq hp
  refine ⟨hai,p,⟨hc.elementary.mem,hnp⟩,fun j hj ↦ ?_⟩
  have e : p j = q j := by simpa [show j ∉ zeroDomain V a from off j hj] using congrFun he j
  rw [e]
  split
  · next eq => exact eq.symm ▸ h₁
  · next ne =>
    have h := (sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ univ.erase i) ↦ mul_nonneg (ha.pos k) (hp k))).mp h₀ j
      (mem_erase.mpr ⟨ne,mem_univ _⟩)
    exact (mul_eq_zero.mp h).resolve_left hj

end GroupOptimization.TrimodularIP.Neighbors
