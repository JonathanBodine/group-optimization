import GeneralDeltaChallenges.FlowCertificate
import GeneralDeltaIP.FlowTariff.Results

/-! # A signed potential supported on a balanced shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {S : Finset V} {e : I}

omit [LinearOrder V] [Fintype I] in
theorem shore_potential (h : balanced f S) :
    ∃ p : V → ℤ, ∀ j, |Values f j ⬝ᵥ p| = if crosses S (f j) then 1 else 0 := by
  obtain ⟨η,sign,b⟩ := h
  unfold Signs at sign
  let p := fun v ↦ if v ∈ S then η v else 0
  refine ⟨p,fun j ↦ ?_⟩
  rw [dotProduct_comm,Values,Dart.val,dotProduct_sub,dot_atom,dot_atom]
  have val (x : State V) : |sgn x.2| = 1 := by cases x.2 <;> simp [sgn]
  by_cases u : (f j).tail.1 ∈ S
  · by_cases v : (f j).head.1 ∈ S
    · have eq := b j ⟨u,v⟩
      rw [Values,Dart.val,dotProduct_sub,dot_atom,dot_atom] at eq
      simp only [p,ite_eq_left u,ite_eq_left v,eq]
      simp [crosses,u,v]
    simp [p,crosses,u,v,abs_mul,sign,val]
  by_cases v : (f j).head.1 ∈ S <;> simp [p,crosses,u,v,abs_mul,sign,val]

omit [Fintype I] in
theorem absorb (h : balanced f S ∨ balanced f Sᶜ) (cross : crosses S (f e)) :
    ∃ p : V → ℤ, ∀ j, Values f j ⬝ᵥ p ≤ bill S f e j := by
  obtain ⟨p,hp⟩ : ∃ p : V → ℤ, ∀ j, |Values f j ⬝ᵥ p| = if crosses S (f j) then 1 else 0 := by
    rcases h with h|h
    · exact shore_potential h
    obtain ⟨p,hp⟩ := shore_potential h
    refine ⟨p,fun j ↦ ?_⟩
    have t : crosses Sᶜ (f j) ↔ crosses S (f j) := by simp [crosses]; tauto
    rw [hp,t]
  have edge := hp e
  rw [ite_eq_left cross] at edge
  by_cases eq : Values f e ⬝ᵥ p = 1
  · refine ⟨-p,fun j ↦ ?_⟩
    rw [dotProduct_neg,bill]
    by_cases h : j = e
    · subst j
      simp [eq,cross]
    rw [ite_eq_right h,sub_zero,← hp]
    exact neg_le_abs _
  refine ⟨p,fun j ↦ ?_⟩
  rw [bill]
  by_cases h : j = e
  · subst j
    rw [ite_eq_left cross,ite_eq_left rfl]
    rw [((abs_eq (by decide : (0:ℤ) ≤ 1)).mp edge).resolve_left eq]
    decide
  rw [ite_eq_right h,sub_zero,← hp]
  exact le_abs_self _

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
