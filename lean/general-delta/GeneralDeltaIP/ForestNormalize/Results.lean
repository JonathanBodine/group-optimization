import GeneralDeltaChallenges.ForestNormalize

/-! # Changing between vertex potentials and signed root-path differences -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset
open scoped Classical

variable {E V : Type} [Fintype V]

private theorem combine (F : E → V → ℚ) (b : V → ℚ) (u : E → ℚ)
    (eq : ∀ e, ∑ t, b t * F e t = u e) : u ∈ rows F := by
  have same : u = ∑ t, b t • (fun e ↦ F e t) := by
    funext e
    rw [Finset.sum_apply]
    exact (eq e).symm
  rw [same]
  exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)

private theorem evaluate (T : Tree V) (valid : Valid T) (h : V → ℚ)
    (zero : ∀ v ∉ live T, h v = 0) (v : V) :
    ∑ t, (h t - h (T.up t)) * mark (T.P v) t = h v := by
  induction v using WellFounded.induction (measure T.ht).wf with
  | h v ih =>
    by_cases hv : v ∈ live T
    · have prev := ih (T.up v) (valid.2 v hv)
      have split (t) : mark (T.P v) t = mark (T.P (T.up v)) t +
          (if t = v then 1 else 0) := by
        rw [T.prev]
        by_cases eq : t = v
        · subst t
          simp [mark,show v ∈ T.P v from hv]
        simp [mark,eq]
      simp only [split,mul_add,sum_add_distrib,prev,mul_ite,mul_one,mul_zero,
        sum_ite_eq',mem_univ,ite_true]
      ring
    simp [valid.1 v hv,zero v hv,mark]

private theorem integrate (T : Tree V) (valid : Valid T) (r : V → ℚ)
    (sign : ∀ t, polarity (r t)) (h : V → ℚ) (zero : ∀ v ∉ live T, h v = 0)
    (v : V) (c : ℚ) :
    ∑ t, ((h t - h (T.up t)) * r t) * term r (T.P v) c t = h v * c := by
  calc
    _ = ∑ t, ((h t - h (T.up t)) * mark (T.P v) t) * c := by
      apply Finset.sum_congr rfl
      intro t _
      unfold term
      rcases sign t with eq|eq <;> rw [eq] <;> ring
    _ = _ := by rw [← sum_mul,evaluate T valid h zero]

theorem normalize : Normalize := by
  intro V E _ T a z r x y valid sign
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let h (t) := r i * mark (T.P t) i
    apply combine _ h
    intro e
    have eval (t) : h t * incidence T a z x y e t =
        (if t = a e then h t * x e else 0) + (if t = z e then h t * y e else 0) := by
      by_cases ht : t ∈ live T
      · simp [incidence,ht,mul_add,mul_ite]
      have zero : h t = 0 := by simp [h,mark,valid.1 t ht]
      simp [zero]
    simp only [eval,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,chart,column,
      Pi.add_apply,term,h]
    ring
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let h (t : V) : ℚ := if i ∈ live T ∧ i = t then 1 else 0
  have zero (v) (hv : v ∉ live T) : h v = 0 := by
    exact ite_eq_right (fun he : i ∈ live T ∧ i = v ↦ hv (he.2 ▸ he.1))
  apply combine _ (fun t ↦ (h t - h (T.up t)) * r t)
  intro e
  simp only [chart,column,Pi.add_apply,mul_add,sum_add_distrib,integrate T valid r sign h zero]
  by_cases hi : i ∈ live T <;> simp [incidence,h,hi,ite_mul]

end GroupOptimization.GeneralDeltaIP.ForestLift
