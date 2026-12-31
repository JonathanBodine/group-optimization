import GeneralDeltaIP.FlowEquality.ActiveCut
import GeneralDeltaIP.BalancedSheets.Results

/-! # Infinitesimal rescaling at vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset GainGraphs
open scoped Classical

variable {V I K U : Type} [Field K] (f : I → Dart V)

theorem signs (R : Finset V) (good : ¬Negative f R) :
    ∃ σ : State V → K, (∀ x, σ x ≠ 0) ∧ (∀ x, σ (mate x) = -σ x) ∧
      ∀ i, (f i).tail.1 ∈ R → (f i).head.1 ∈ R → σ (f i).tail = σ (f i).head := by
  obtain ⟨A,_,coh,cover,closed⟩ := Gain.balancedSheets (lift (Set.range f)) (both R)
    (both_stable f R) good
  have flip (x : State V) (m : x.1 ∈ R) : mate x ∈ A ↔ x ∉ A :=
    ⟨fun b a ↦ coh.1 x a (mate_distinct x) b,fun no ↦
      (cover _ (in_both.mpr m)).resolve_left no⟩
  let σ : State V → K := fun x ↦
    if (if x.1 ∈ R then x ∈ A else x.2 = true) then 1 else -1
  refine ⟨σ,fun x ↦ by unfold σ; split_ifs <;> simp,?_,?_⟩
  · intro x
    by_cases m : x.1 ∈ R
    · have t : (mate x).1 ∈ R := m
      by_cases a : x ∈ A <;> simp [σ,m,t,flip x m,a]
    obtain ⟨v,b⟩ := x
    cases b <;> simp [σ,mate] at m ⊢ <;> simp [m]
  intro i a b
  have e : (lift (Set.range f)).adj (f i).tail (f i).head :=
    lift_edge ⟨i,Or.inl ⟨rfl,rfl⟩⟩
  have eq : (f i).tail ∈ A ↔ (f i).head ∈ A :=
    ⟨fun m ↦ closed _ m _ (in_both.mpr b) e,
      fun m ↦ closed _ m _ (in_both.mpr a) ((lift _).symm e)⟩
  simp [σ,a,b,eq]

variable [Fintype I] [Fintype V] (δ : I ⊕ V → Var V I) (σ : State V → Fn V I)

def gauge : Var V I :=
  ∑ e, ((σ (leftEnd f e) + σ (rightEnd f e)) * variableAt e) • δ e

theorem gauge_apply (x : Fn V I) :
    gauge f δ σ x =
      ∑ e, ((σ (leftEnd f e) + σ (rightEnd f e)) * variableAt e) * δ e x := by
  simp [gauge]

theorem gauge_matrix (basis : Basis δ) (c : I ⊕ V → ℂ) :
    (generic f c).map (gauge f δ σ) =
      diagonal σ * generic f c + generic f c * diagonal σ := by
  rw [derive_generic]
  have hit (i) : gauge f δ σ (variableAt i) =
      (σ (leftEnd f i) + σ (rightEnd f i)) * variableAt i := by
    rw [gauge_apply,sum_eq_single i]
    · simp [basis i]
    · intro e _ ne; simp [basis e,ne]
    simp
  rw [generic_eq,adjacency,adjacency,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hit]
  ext x y
  simp only [Matrix.add_apply,diagonal_mul,mul_diagonal,alt,of_apply,map_mul]
  unfold variableAt fieldConst
  by_cases a : leftEnd f i = x ∧ rightEnd f i = y
  · obtain ⟨rfl,rfl⟩ := a
    split_ifs <;> ring
  by_cases b : leftEnd f i = y ∧ rightEnd f i = x
  · obtain ⟨rfl,rfl⟩ := b
    split_ifs <;> ring
  simp [a,b]

theorem gauge_inv (basis : Basis δ) (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1)
    (x y : State V) : gauge f δ σ (inv f c x y) = -(σ x + σ y) * inv f c x y := by
  let A := generic f c
  have unit := generic_unit f c base
  have e : A⁻¹.map (gauge f δ σ) = -(A⁻¹ * diagonal σ + diagonal σ * A⁻¹) := by
    rw [derive_inv _ A unit,gauge_matrix _ _ _ basis,Matrix.mul_add,Matrix.add_mul,
      ← Matrix.mul_assoc A⁻¹ A,A.nonsing_inv_mul unit,Matrix.one_mul,
      Matrix.mul_assoc A⁻¹ _ A⁻¹,Matrix.mul_assoc,A.mul_nonsing_inv unit,Matrix.mul_one]
  have eq := congrArg (fun M ↦ M x y) e
  simp [A,inv] at eq ⊢
  rw [eq]
  ring

end GroupOptimization.GeneralDeltaIP.Flow.Equality
