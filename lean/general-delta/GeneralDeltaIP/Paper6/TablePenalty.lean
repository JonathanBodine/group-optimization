import GeneralDeltaIP.Paper6.TableTruncation
import GeneralDeltaIP.Paper6.TableTransform

/-! # Integral half-distance penalties

We use the increasing marginal costs from `FlowAnchor` with parity
on the sum-zero plane to keep the step charges integral. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns GroupConstrainedIP Ports
open Flow.Tables (same_sign travel grows)
open scoped Classical

theorem half_eq {u t : Triple} (hu : u ∈ W) (ht : t ∈ W) : 2 * half u t = travel u t := by
  simp only [W,Set.mem_ofPred] at hu ht
  simp only [half,travel,Fin.sum_univ_three,abs_eq_max_neg]
  omega

theorem plane_sum {D : Type} {v : D → Triple} (hv : ∀ i, v i ∈ W) (U : Finset D) :
    ∑ i ∈ U, v i ∈ W := by
  induction U using Finset.induction_on with
  | empty => simp [W]
  | insert l U hl ih => rw [sum_insert hl]; exact plane_add (hv l) ih

theorem half_grows {D : Type} {v : D → Triple} {u t : Triple} {l : D} {S U : Finset D}
    (hu : u ∈ W) (ht : t ∈ W) (hv : ∀ i, v i ∈ W) (sub : S ⊆ U)
    (same : ∀ k, (∀ i, 0 ≤ v i k) ∨ (∀ i, v i k ≤ 0)) :
    half u (t + ∑ i ∈ S, v i + v l) - half u (t + ∑ i ∈ S, v i) ≤
    half u (t + ∑ i ∈ U, v i + v l) - half u (t + ∑ i ∈ U, v i) := by
  have h := grows (u := u) (t := t) (l := l) sub same
  have x := plane_add ht (plane_sum hv S)
  have y := plane_add ht (plane_sum hv U)
  rw [← half_eq hu (plane_add x (hv l)),← half_eq hu x,
    ← half_eq hu (plane_add y (hv l)),← half_eq hu y] at h
  omega

theorem half_increments {D : Type} {v : D → Triple} (u t : Triple)
    (hu : u ∈ W) (ht : t ∈ W) (hv : ∀ i, v i ∈ W)
    (same : ∀ k, (∀ i, 0 ≤ v i k) ∨ (∀ i, v i k ≤ 0)) (U : Finset D) :
    ∃ w : D → ℤ, half u (t + ∑ i ∈ U, v i) = half u t + ∑ i ∈ U, w i ∧
      ∀ S ⊆ U, half u (t + ∑ i ∈ S, v i) ≤ half u t + ∑ i ∈ S, w i := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,by simp,fun S e ↦ by simp [Finset.subset_empty.mp e]⟩
  | @insert l U hl ih =>
    obtain ⟨w,eq,base⟩ := ih
    let δ := half u (t + ∑ i ∈ U, v i + v l) - half u (t + ∑ i ∈ U, v i)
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
      have g := half_grows (v := v) (l := l) hu ht hv subS same
      have f := base _ subS
      rw [← add_sum_erase _ v a,← add_sum_erase _ w' a,sub subS,
        add_comm (v l),← add_assoc,show w' l = δ by simp [w']]
      unfold δ
      omega
    have hs : S ⊆ U := fun i hi ↦ (mem_insert.mp (hS hi)).resolve_left
      (fun eq ↦ a (eq ▸ hi))
    rw [sub hs]
    exact base S hs

theorem halfPenalty : HalfPenalty := by
  intro G _ T t ex ht
  refine ⟨fun i ↦ half_eq ht (T.valid i),?_⟩
  intro i j
  obtain ⟨d,v,a,w,q,h,c,good,sub⟩ := ex i j
  obtain ⟨z,tot,bound⟩ := half_increments t (T.q i) ht (T.valid i)
    (fun l ↦ (good l).1.1) (same_sign (fun l ↦ (good l).2)) univ
  rw [q,add_sub_cancel] at tot
  refine ⟨d,v,a,fun l ↦ w l + z l,q,h,?_,good,fun S ↦ ?_⟩
  · rw [sum_add_distrib,c]
    simp only [penalty,tot]
    abel
  obtain ⟨_,⟨k,hq,ha,rfl⟩,le⟩ := sub S
  refine ⟨_,⟨k,hq,ha,rfl⟩,?_⟩
  rw [sum_add_distrib]
  simp only [penalty,hq]
  linarith [bound S (subset_univ S)]

theorem closure : Closure := ⟨rootComposition,boxRestriction,halfPenalty,truncation⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
