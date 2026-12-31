import GeneralDeltaIP.FlowCone.Vertices

/-! # A binary circulation crosses each cut evenly -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

variable [Fintype V]

theorem edge_even (S : Finset V) (d : Dart V) :
    (2:ℤ) ∣ (if crosses S d then 1 else 0) -
      (fun v ↦ if v ∈ S then (1:ℤ) else 0) ⬝ᵥ d.val := by
  obtain ⟨⟨u,a⟩,⟨v,b⟩,ne⟩ := d
  rw [Dart.val,dotProduct_sub,dot_atom,dot_atom]
  by_cases t : u ∈ S <;> by_cases h : v ∈ S <;> cases a <;> cases b <;>
    simp [crosses,sgn,t,h]

theorem load_even (h : flux f z = 0) (S : Finset V) : (2:ℤ) ∣ load f z S := by
  let p v := if v ∈ S then (1:ℤ) else 0
  have zero := dot_flux f z p
  rw [h,dotProduct_zero] at zero
  rw [← sub_zero (load f z S),zero,load,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  have d := dvd_mul_of_dvd_right (edge_even S (f i)) (z i)
  simpa [mul_sub,mul_ite,Values,p] using d

theorem binaryValid : BinaryValid := by
  intro V I _ _ f x hb flow
  have nn (i) : 0 ≤ x i := by rcases hb i with h|h <;> simp [h]
  refine ⟨nn,flow,fun S e hit ↦ ?_⟩
  have pos : x e ≤ load f x S := by
    unfold load
    rw [← add_sum_erase _ _ (mem_univ e),ite_eq_left hit]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ by split; exact nn _; exact le_rfl)
  have := load_even flow S
  have := hb e
  omega

end GroupOptimization.GeneralDeltaIP.Flow.Cone
