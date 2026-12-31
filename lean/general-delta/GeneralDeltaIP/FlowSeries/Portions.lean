import GeneralDeltaChallenges.FlowSeries
import GeneralDeltaIP.FlowRepair.Basic
import GeneralDeltaIP.FlowTrail.Results

/-! # Regrouping a selected family of steps by menu -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

theorem total_portions {α : Type} [AddCommMonoid α] {s : ℕ} (p : I → Fin s) (f : I → α)
    (S : Finset I) : ∑ i, portion p f S i = ∑ l ∈ S, f l := by
  unfold portion
  rw [sum_comm]
  simp

theorem portion_sigma {α : Type} [AddCommMonoid α] {s : ℕ} {d : Fin s → ℕ}
    (f : (Σ i, Fin (d i)) → α) (S : Finset (Σ i, Fin (d i))) (i : Fin s) :
    portion Sigma.fst f S i = ∑ j ∈ univ.filter (fun j ↦ (⟨i,j⟩ : Σ k, Fin (d k)) ∈ S),
      f ⟨i,j⟩ := by
  let u : Fin (d i) → Σ k, Fin (d k) := fun l ↦ ⟨i,l⟩
  let A := univ.filter fun j ↦ u j ∈ S
  have eq : S.filter (fun j ↦ j.1 = i) = A.image u := by
    ext ⟨k,j⟩
    constructor
    · intro h
      obtain ⟨h,e⟩ := mem_filter.mp h
      change k = i at e
      subst k
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    intro h
    obtain ⟨j,a,eq⟩ := mem_image.mp h
    rw [← eq]
    exact mem_filter.mpr ⟨(mem_filter.mp a).2,rfl⟩
  unfold portion
  rw [← sum_filter,eq,sum_image]
  intro j _ k _ eq
  exact Sigma.mk.inj_iff.mp eq |>.2 |> eq_of_heq

theorem Series.Reaches.marked (h : D.Reaches S z) :
    mark J.T z - mark J.T J.x = ∑ l ∈ S, D.gain l := by
  rw [← total_portions D.slot D.gain S,← net_eq]
  exact sum_congr rfl fun i _ ↦ h.2.1 i

theorem Series.Reaches.balance (h : D.Reaches S z) : J.effect z = ∑ l ∈ S, D.delta l := by
  rw [← total_portions D.slot D.delta S]
  apply sum_congr rfl
  intro i _
  rw [contrib,h.1,portion,portion,emit_sum]
  apply sum_congr rfl
  intro l _
  by_cases e : D.slot l = i <;> simp [e,Series.delta,emit_zero]


end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
