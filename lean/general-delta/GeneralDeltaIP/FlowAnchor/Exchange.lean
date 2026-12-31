import GeneralDeltaIP.FlowAnchor.Marginal

/-! # Splitting the key penalty among the steps of an exchange -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type} [AddCommGroup G]
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

theorem increments {D : Type} {v : D → Triple} (u t : Triple)
    (same : ∀ k, (∀ i, 0 ≤ v i k) ∨ (∀ i, v i k ≤ 0)) (U : Finset D) :
    ∃ w : D → ℤ, travel u (t + ∑ i ∈ U, v i) = travel u t + ∑ i ∈ U, w i ∧
      ∀ S ⊆ U, travel u (t + ∑ i ∈ S, v i) ≤ travel u t + ∑ i ∈ S, w i := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,by simp,fun S e ↦ by simp [Finset.subset_empty.mp e]⟩
  | @insert l U hl ih =>
    obtain ⟨w,eq,base⟩ := ih
    let δ := travel u (t + ∑ i ∈ U, v i + v l) - travel u (t + ∑ i ∈ U, v i)
    let w' := fun i ↦ if i = l then δ else w i
    have sub {S} (h : S ⊆ U) : ∑ i ∈ S, w' i = ∑ i ∈ S, w i :=
      sum_congr rfl fun i hi ↦ ite_eq_right (show i ≠ l by rintro rfl; exact hl (h hi))
    refine ⟨w',?_,?_⟩
    · rw [sum_insert hl,sum_insert hl,sub (Subset.refl _),add_comm (v l),← add_assoc]
      rw [show w' l = δ by simp [w']]
      unfold δ
      omega
    intro S hS
    by_cases a : l ∈ S
    · have subS : S.erase l ⊆ U := fun i hi ↦
        (mem_insert.mp (hS (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
      have g := grows (v := v) (u := u) (t := t) (l := l) subS same
      have f := base _ subS
      rw [← add_sum_erase _ v a,← add_sum_erase _ w' a,sub subS,
        add_comm (v l),← add_assoc,show w' l = δ by simp [w']]
      unfold δ
      omega
    have hs : S ⊆ U := fun i hi ↦ (mem_insert.mp (hS hi)).resolve_left
      (fun eq ↦ a (eq ▸ hi))
    rw [sub hs]
    exact base S hs

theorem tiltExchange : TiltExchange := by
  intro G _ M p b ex nn i j
  obtain ⟨d,v,a,w,q,h,c,good,sub⟩ := ex i j
  obtain ⟨z,tot,bound⟩ := increments p (M.q i) (same_sign (fun l ↦ (good l).2)) univ
  rw [q,add_sub_cancel] at tot
  refine ⟨d,v,a,fun l ↦ b*w l + z l,q,h,?_,good,fun S ↦ ?_⟩
  · rw [sum_add_distrib,← Finset.mul_sum,c]
    simp only [recost,tot]
    ring
  obtain ⟨t,⟨j,hq,ha,hc⟩,le⟩ := sub S
  refine ⟨_,⟨j,hq,ha,rfl⟩,?_⟩
  rw [sum_add_distrib,← Finset.mul_sum]
  simp only [recost,hq,hc]
  linarith [mul_le_mul_of_nonneg_left le nn,bound S (subset_univ S)]

end GroupOptimization.GeneralDeltaIP.Flow.Tables
