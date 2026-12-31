import GeneralDeltaChallenges.ReadingCap
import GeneralDeltaIP.ReadingBox.Results
import GeneralDeltaIP.Cap.Duality

/-! # Integral readings of potentials constant on disjoint sets

Inside each set a signed pair evaluates to the sum of two signed
copies of the same integer. The parity is independent of both signs.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix Finset Cap
open Stable.Box (act atLit)

theorem evenRead : EvenRead := by
  intro N m p A B dis b
  let x := fun j ↦ ∑ i, if j ∈ B i then b i else 0
  have same (i) (j) (mem : j ∈ B i) : x j = b i := by
    unfold x
    rw [sum_eq_single i, ite_eq_left mem]
    · intro k _ ne
      exact ite_eq_right (fun hk ↦ disjoint_left.mp (dis ne) hk mem)
    simp
  refine ⟨x,same,?_⟩
  rintro i e ⟨s,u,v,hu,hv,_,eq⟩
  have signed : Even (row A (e,s) ⬝ᵥ x) := by
    rw [eq, add_dotProduct, unit_dot, unit_dot, atLit, atLit, same i _ hu, same i _ hv]
    cases u.2 <;> cases v.2 <;> simp [act]
  cases s
  · change Even (-(A e) ⬝ᵥ x) at signed
    rw [neg_dotProduct, even_neg] at signed
    exact signed
  exact signed

theorem integral_iff {N : ℕ} (C : Chart N) (z : Fin N → ℤ) :
    z ∈ Saturation.integralPoints (Binary.dual (rowSpace C.proj)) ↔ C.proj *ᵥ z = 0 := by
  change (fun i ↦ (z i : ℚ)) ∈ Binary.dual (rowSpace C.proj) ↔ _
  rw [dual_rowSpace, LinearMap.mem_ker, mulVecLin_apply]
  have cast : (fun i ↦ ((C.proj *ᵥ z) i : ℚ)) =
      C.proj.map (Int.castRingHom ℚ) *ᵥ (fun i ↦ (z i : ℚ)) :=
    funext ((Int.castRingHom ℚ).map_mulVec C.proj z)
  rw [← cast]
  simp [funext_iff]

end GroupOptimization.GeneralDeltaIP.Gain.Reading
